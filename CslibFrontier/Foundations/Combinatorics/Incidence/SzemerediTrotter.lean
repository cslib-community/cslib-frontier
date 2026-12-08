/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Straight-Line Crossing Number, Szemerédi–Trotter, `k`-Rich Lines, and Elekes Sum–Product

This module develops straight-line graph drawings in `ℝ²` (`Cslib.Incidence.StraightLineDrawing`)
and proves the Crossing Number Inequality, the Szemerédi–Trotter point–line incidence theorem, the
`k`-rich lines bound, and Elekes's sum–product lower bound without topological Jordan-curve
machinery ([AjtaiChvatalNewbornSzemeredi1982]; [Leighton1983]; [Szekely1997];
[SzemerediTrotter1983]; [Elekes1997]).

## Main definitions

* `Cslib.Incidence.StraightLineDrawing`: injective vertex placement `V → ℝ × ℝ` with no vertex
  lying in any Mathlib `openSegment ℝ` edge segment.
* `Cslib.Incidence.StraightLineDrawing.Crosses`,
  `Cslib.Incidence.StraightLineDrawing.crossingPairs`,
  `Cslib.Incidence.StraightLineDrawing.crossingCount`: proper crossings between distinct edges.
* `Cslib.Incidence.AffineLineR2`, `Cslib.Incidence.AffineLineR2.Contains`,
  `Cslib.Incidence.incidenceCount`, `Cslib.Incidence.richLines`: affine lines in `ℝ²`,
  point–line incidence count, and `k`-rich line selection.

## Main results

* `Cslib.Incidence.StraightLineDrawing.disjoint_of_crosses`: distinct crossing edges share no
  endpoints.
* `Cslib.Incidence.StraightLineDrawing.crossingCount_eq_zero_iff`: `D.crossingCount = 0` iff no
  two distinct edges cross.
* `Cslib.Incidence.StraightLineDrawing.edgeCount_le_three_mul_sub_six`: every crossing-free
  straight-line drawing on `n ≥ 3` vertices has at most `3 * n - 6` edges.
* `Cslib.Incidence.StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount`: `(e : ℤ) - 3n ≤
  cr(D)` for all `n : ℕ`.
* `Cslib.Incidence.StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount`: straight-line
  Crossing Number Inequality `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount` (`4 * n ≤ e`), plus the
  rectilinear crossing-number lower bound `Cslib.Incidence.crossingCount_completeBipartite_ge` for
  `K_{m,m}` (`8 ≤ m`).
* `Cslib.Incidence.szemerediTrotter_incidences_le` and
  `Cslib.Incidence.szemerediTrotter_incidences_le_cube`: Szemerédi–Trotter bound
  `(I : ℝ) ≤ (32 : ℝ) ^ (1 / 3 : ℝ) * m ^ (2 / 3 : ℝ) * n ^ (2 / 3 : ℝ) + 4 * n + m` and exact
  cube-free form `(I - m - 4 * n) ^ 3 ≤ 32 * m ^ 2 * n ^ 2`.
* `Cslib.Incidence.richLines_card_le`: `k`-rich lines bound `m_k ≤ 256 n^2 / (k-1)^3 + 8 n / (k-1)`
  for `2 ≤ k`.
* `Cslib.Incidence.elekes_sum_product_ge`: unconditional Elekes sum–product bound
  `(3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card` for every
  finite `A : Finset ℝ`.

## Scope

* All graph-drawing theorems quantify over straight-line drawings (`StraightLineDrawing`) in `ℝ²`,
  proved via maximal crossing-free triangulations and Euclidean triangle angle sums; general
  topological crossing numbers `cr(G)` (arbitrary Jordan arcs), bent-wire/polyline layouts, and
  VLSI area bounds are not covered.
* The Crossing Number Inequality is proved in its straight-line restriction with constant `1 / 64`
  and threshold `4 * n ≤ e` ([AjtaiChvatalNewbornSzemeredi1982]; [Leighton1983]; [Szekely1997]).
* `crossingCount_completeBipartite_ge` gives a rectilinear (straight-line) crossing-number lower
  bound for `K_{m,m}` (`8 ≤ m`, ensuring `4 * n ≤ e`).

## References

* [M. Ajtai, V. Chvátal, M. M. Newborn, and E. Szemerédi, *Crossing-free
  subgraphs*][AjtaiChvatalNewbornSzemeredi1982].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [F. T. Leighton, *Complexity Issues in VLSI*][Leighton1983].
* [L. A. Székely, *Crossing numbers and hard Erdős problems in discrete
  geometry*][Szekely1997].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
-/

open scoped BigOperators Pointwise

namespace Cslib.Incidence

/-! ### Section 1: Open segments, straight-line drawings, and crossing pairs -/

private def cross2 (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private def sub2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)

private def distSq2 (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private theorem mem_openSegment_prod_iff {a b q : ℝ × ℝ} :
    q ∈ openSegment ℝ a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  simp only [openSegment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨v, hv, by linarith only [hu, huv], ?_⟩
    have hu_eq : u = 1 - v := by linarith only [huv]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hu_eq]
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, t, sub_pos.mpr ht1, ht0, by ring, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]

private theorem distSq2_pos {a b : ℝ × ℝ} (hab : a ≠ b) : 0 < distSq2 b a := by
  by_contra hle
  have hsq : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = 0 :=
    le_antisymm (le_of_not_gt hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h1 : b.1 - a.1 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [hsq, sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
  have h2 : b.2 - a.2 = 0 :=
    sq_eq_zero_iff.mp (by linarith only [hsq, sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
  exact hab (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)

private noncomputable def lineCoord (a b p : ℝ × ℝ) : ℝ :=
  ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) / distSq2 b a

private theorem line_coord_repr {a b p : ℝ × ℝ} (hab : a ≠ b)
    (hcol : cross2 (sub2 b a) (sub2 p a) = 0) :
    p = (a.1 + lineCoord a b p * (b.1 - a.1), a.2 + lineCoord a b p * (b.2 - a.2)) := by
  have hne : distSq2 b a ≠ 0 := (distSq2_pos hab).ne'
  simp only [cross2, sub2, lineCoord, distSq2] at hcol hne ⊢
  ext <;> dsimp only
  · field_simp
    linear_combination -(b.2 - a.2) * hcol
  · field_simp
    linear_combination (b.1 - a.1) * hcol

private theorem mem_openSegment_or_of_collinear_inter {a b c d : ℝ × ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hc : cross2 (sub2 b a) (sub2 c a) = 0)
    (hd : cross2 (sub2 b a) (sub2 d a) = 0)
    (hq : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    a ∈ openSegment ℝ c d ∨ b ∈ openSegment ℝ c d ∨
      c ∈ openSegment ℝ a b ∨ d ∈ openSegment ℝ a b := by
  rcases hq with ⟨q, hq1, hq2⟩
  rcases mem_openSegment_prod_iff.mp hq1 with ⟨s, hs0, hs1, hqs⟩
  rcases mem_openSegment_prod_iff.mp hq2 with ⟨t, ht0, ht1, hqt⟩
  let u := sub2 b a
  let coord : ℝ × ℝ → ℝ := lineCoord a b
  have hdpos : 0 < distSq2 b a := distSq2_pos hab
  have hca : coord a = 0 := by simp only [coord, lineCoord, sub_self, zero_mul, add_zero, zero_div]
  have hcb : coord b = 1 := by
    simp only [coord, lineCoord]
    rw [show (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) =
      distSq2 b a by simp only [distSq2]; ring, div_self hdpos.ne']
  have hmem_of_Ioo {x y z : ℝ × ℝ} (hx : cross2 u (sub2 x a) = 0)
      (hy : cross2 u (sub2 y a) = 0) (hz : cross2 u (sub2 z a) = 0)
      (hxy : coord x ≠ coord y)
      (hbt : (coord x < coord z ∧ coord z < coord y) ∨
        (coord y < coord z ∧ coord z < coord x)) : z ∈ openSegment ℝ x y := by
    have hden : coord y - coord x ≠ 0 := sub_ne_zero.mpr hxy.symm
    let r := (coord z - coord x) / (coord y - coord x)
    have hr01 : 0 < r ∧ r < 1 := by
      rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2)),
          (div_lt_one (sub_pos.mpr (h1.trans h2))).mpr (by linarith only [h2])⟩
      · exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr (h1.trans h2)),
          (div_lt_one_of_neg (sub_neg.mpr (h1.trans h2))).mpr (by linarith only [h1])⟩
    have hr_lin : coord z = (1 - r) * coord x + r * coord y := by
      dsimp only [r]; field_simp [hden]; ring
    refine mem_openSegment_prod_iff.mpr ⟨r, hr01.1, hr01.2, ?_⟩
    conv_lhs => rw [line_coord_repr hab hz]
    rw [line_coord_repr hab hx, line_coord_repr hab hy]
    ext <;> dsimp only <;> simp only [coord] at hr_lin <;> rw [hr_lin] <;> ring
  have hcoord_cd : coord c ≠ coord d := fun heq => hcd <| by
    rw [line_coord_repr hab hc, line_coord_repr hab hd]
    change (a.1 + coord c * (b.1 - a.1), a.2 + coord c * (b.2 - a.2)) = _
    rw [heq]
  have hqs_c : coord q = s := by
    have h1 := congrArg Prod.fst hqs
    have h2 := congrArg Prod.snd hqs
    simp only [coord, lineCoord, distSq2] at h1 h2 ⊢
    rw [h1, h2, show (((1 - s) * a.1 + s * b.1 - a.1) * (b.1 - a.1) +
        ((1 - s) * a.2 + s * b.2 - a.2) * (b.2 - a.2)) =
      s * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) by ring]
    exact mul_div_cancel_right₀ s hdpos.ne'
  have hqt_c : coord q = (1 - t) * coord c + t * coord d := by
    have h1 := congrArg Prod.fst hqt
    have h2 := congrArg Prod.snd hqt
    simp only [coord, lineCoord, h1, h2]
    ring
  have hq_01 : 0 < coord q ∧ coord q < 1 := hqs_c ▸ ⟨hs0, hs1⟩
  have hq_cd : (coord c < coord q ∧ coord q < coord d) ∨
      (coord d < coord q ∧ coord q < coord c) := by
    rcases lt_trichotomy (coord c) (coord d) with hlt | heq | hgt
    · exact Or.inl ⟨by nlinarith only [ht0, hlt, hqt_c], by nlinarith only [ht1, hlt, hqt_c]⟩
    · exact (hcoord_cd heq).elim
    · exact Or.inr ⟨by nlinarith only [ht1, hgt, hqt_c], by nlinarith only [ht0, hgt, hqt_c]⟩
  have ha0 : cross2 u (sub2 a a) = 0 := by simp only [cross2, sub2, sub_self, mul_zero]
  have hb0 : cross2 u (sub2 b a) = 0 := by
    simp only [u, cross2, sub2]
    ring
  by_cases hc01 : 0 < coord c ∧ coord c < 1
  · exact Or.inr (Or.inr (Or.inl (hmem_of_Ioo ha0 hb0 hc (by linarith only [hca, hcb])
      (Or.inl ⟨hca ▸ hc01.1, hcb ▸ hc01.2⟩))))
  by_cases hd01 : 0 < coord d ∧ coord d < 1
  · exact Or.inr (Or.inr (Or.inr (hmem_of_Ioo ha0 hb0 hd (by linarith only [hca, hcb])
      (Or.inl ⟨hca ▸ hd01.1, hcb ▸ hd01.2⟩))))
  by_cases ha_cd : (coord c < 0 ∧ 0 < coord d) ∨ (coord d < 0 ∧ 0 < coord c)
  · exact Or.inl (hmem_of_Ioo hc hd ha0 hcoord_cd (hca.symm ▸ ha_cd))
  by_cases hb_cd : (coord c < 1 ∧ 1 < coord d) ∨ (coord d < 1 ∧ 1 < coord c)
  · exact Or.inr (Or.inl (hmem_of_Ioo hc hd hb0 hcoord_cd (hcb.symm ▸ hb_cd)))
  have hcontra {x y : ℝ × ℝ} (hx : cross2 u (sub2 x a) = 0) (hy : cross2 u (sub2 y a) = 0)
      (hxy_lt : coord x < coord q ∧ coord q < coord y)
      (hx01 : ¬ (0 < coord x ∧ coord x < 1)) (hy01 : ¬ (0 < coord y ∧ coord y < 1))
      (hx0 : ¬ (coord x < 0 ∧ 0 < coord y)) (hy1 : ¬ (coord x < 1 ∧ 1 < coord y)) :
      a = x ∧ b = y := by
    have hxle : coord x ≤ 0 := not_lt.mp fun h => hx01 ⟨h, hxy_lt.1.trans hq_01.2⟩
    have hyle : 1 ≤ coord y := not_lt.mp fun h => hy01 ⟨hq_01.1.trans hxy_lt.2, h⟩
    have hxe : coord x = 0 :=
      by_contra fun hne0 => hx0 ⟨lt_of_le_of_ne hxle hne0, hq_01.1.trans hxy_lt.2⟩
    have hye : coord y = 1 :=
      by_contra fun hne1 => hy1 ⟨hxy_lt.1.trans hq_01.2, lt_of_le_of_ne hyle (Ne.symm hne1)⟩
    have hrx : x = (a.1 + coord x * (b.1 - a.1), a.2 + coord x * (b.2 - a.2)) :=
      line_coord_repr hab hx
    have hry : y = (a.1 + coord y * (b.1 - a.1), a.2 + coord y * (b.2 - a.2)) :=
      line_coord_repr hab hy
    refine ⟨?_, ?_⟩
    · rw [hrx, hxe]
      ext <;> dsimp only <;> ring
    · rw [hry, hye]
      ext <;> dsimp only <;> ring
  exact False.elim (hne (hq_cd.elim
    (fun h => Or.inl (hcontra hc hd h hc01 hd01 (fun h => ha_cd (Or.inl h))
      (fun h => hb_cd (Or.inl h))))
    (fun h => Or.inr (hcontra hd hc h hd01 hc01 (fun h => ha_cd (Or.inr h))
      (fun h => hb_cd (Or.inr h))))))

/-- A straight-line drawing of `G : SimpleGraph V` in `ℝ²`: an injective vertex placement such
that no vertex lies inside the open segment of any edge of `G`. -/
public structure StraightLineDrawing (V : Type*) (G : SimpleGraph V) where
  /-- Placement of each vertex in `ℝ × ℝ`. -/
  pos : V → ℝ × ℝ
  /-- Distinct vertices occupy distinct points in `ℝ²`. -/
  inj : Function.Injective pos
  /-- No vertex lies on the open straight-line segment of any edge. -/
  no_vertex_on_edge : ∀ u v w : V, G.Adj u v → pos w ∉ openSegment ℝ (pos u) (pos v)

/-- Two edges `e₁, e₂ : Sym2 V` cross under `D` when their open segments intersect. -/
public def StraightLineDrawing.Crosses {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u₁ v₁ => Sym2.lift ⟨fun u₂ v₂ =>
    (openSegment ℝ (D.pos u₁) (D.pos v₁) ∩ openSegment ℝ (D.pos u₂) (D.pos v₂)).Nonempty,
    fun a b => by simp only [openSegment_symm ℝ]⟩ e₂,
    fun a b => by induction e₂ using Sym2.ind; simp only [openSegment_symm ℝ]⟩ e₁

@[simp]
public theorem StraightLineDrawing.crosses_mk {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) (u₁ v₁ u₂ v₂ : V) :
    D.Crosses s(u₁, v₁) s(u₂, v₂) ↔
      (openSegment ℝ (D.pos u₁) (D.pos v₁) ∩ openSegment ℝ (D.pos u₂) (D.pos v₂)).Nonempty :=
  Iff.rfl

public theorem StraightLineDrawing.crosses_symm {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) :
    D.Crosses e₁ e₂ ↔ D.Crosses e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  simp only [crosses_mk, Set.inter_comm]

private theorem crosses_noncollinear_of_mem {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hx : D.Crosses s(u₁, v₁) s(u₂, v₂)) :
    ¬ (cross2 (sub2 (D.pos v₁) (D.pos u₁)) (sub2 (D.pos u₂) (D.pos u₁)) = 0 ∧
       cross2 (sub2 (D.pos v₁) (D.pos u₁)) (sub2 (D.pos v₂) (D.pos u₁)) = 0) := by
  rintro ⟨hc, hd⟩
  have h1' : D.pos u₁ ≠ D.pos v₁ := fun heq => h1.ne (D.inj heq)
  have h2' : D.pos u₂ ≠ D.pos v₂ := fun heq => h2.ne (D.inj heq)
  have hne' : ¬ ((D.pos u₁ = D.pos u₂ ∧ D.pos v₁ = D.pos v₂) ∨
      (D.pos u₁ = D.pos v₂ ∧ D.pos v₁ = D.pos u₂)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · apply hne; rw [D.inj ha, D.inj hb]
    · apply hne; rw [D.inj ha, D.inj hb, Sym2.eq_swap]
  rcases mem_openSegment_or_of_collinear_inter h1' h2' hne' hc hd
      ((D.crosses_mk _ _ _ _).mp hx) with hm | hm | hm | hm
  · exact D.no_vertex_on_edge u₂ v₂ u₁ h2 hm
  · exact D.no_vertex_on_edge u₂ v₂ v₁ h2 hm
  · exact D.no_vertex_on_edge u₁ v₁ u₂ h1 hm
  · exact D.no_vertex_on_edge u₁ v₁ v₂ h1 hm

/-- Distinct crossing edges of `G` in a `StraightLineDrawing` share no vertices. -/
public theorem StraightLineDrawing.disjoint_of_crosses {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂)
    (hx : D.Crosses e₁ e₂) : ∀ w : V, w ∈ e₁ → w ∉ e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  rw [SimpleGraph.mem_edgeSet] at he₁ he₂
  have hcol_fail := crosses_noncollinear_of_mem D he₁ he₂ hne hx
  intro w hw1 hw2
  have hshared : (u₁ = u₂ ∧ s(u₁, v₁) = s(u₁, v₁)) ∨ (u₁ = v₂) ∨ (v₁ = u₂) ∨ (v₁ = v₂) := by
    simp only [Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have check_common : ∀ {a b c : V}, G.Adj a b → G.Adj a c → b ≠ c →
      ¬ D.Crosses s(a, b) s(a, c) := by
    intro a b c hab hac hbc hx'
    rcases (D.crosses_mk a b a c).mp hx' with ⟨q, hqb, hqc⟩
    rcases mem_openSegment_prod_iff.mp hqb with ⟨s, hs0, hs1, hqs⟩
    rcases mem_openSegment_prod_iff.mp hqc with ⟨t, _, _, hqt⟩
    have hcross : cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0 := by
      rcases Prod.ext_iff.mp (hqs.symm.trans hqt) with ⟨h1, h2⟩
      have hfst : s * ((D.pos b).1 - (D.pos a).1) = t * ((D.pos c).1 - (D.pos a).1) := by
        linarith only [h1]
      have hsnd : s * ((D.pos b).2 - (D.pos a).2) = t * ((D.pos c).2 - (D.pos a).2) := by
        linarith only [h2]
      simp only [cross2, sub2]
      have hmul : s * (((D.pos b).1 - (D.pos a).1) * ((D.pos c).2 - (D.pos a).2) -
          ((D.pos b).2 - (D.pos a).2) * ((D.pos c).1 - (D.pos a).1)) = 0 := by
        linear_combination ((D.pos c).2 - (D.pos a).2) * hfst - ((D.pos c).1 - (D.pos a).1) * hsnd
      exact (mul_eq_zero.mp hmul).resolve_left hs0.ne'
    exact crosses_noncollinear_of_mem D hab hac (by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hbc rfl
      · exact hac.ne h1) hx' ⟨by simp only [cross2, sub2, sub_self, mul_zero], hcross⟩
  rcases hshared with ⟨rfl, _⟩ | rfl | rfl | rfl
  · exact check_common he₁ he₂ (fun heq => hne (by rw [heq])) hx
  · rw [Sym2.eq_swap] at hne
    exact check_common he₁ he₂.symm (fun heq => hne (by rw [heq, Sym2.eq_swap]))
      (by rwa [show s(u₂, u₁) = s(u₁, u₂) from Sym2.eq_swap] at hx)
  · exact check_common he₁.symm he₂ (fun heq => hne (by rw [Sym2.eq_swap, heq]))
      (by rwa [show s(u₁, v₁) = s(v₁, u₁) from Sym2.eq_swap] at hx)
  · exact check_common he₁.symm he₂.symm (fun heq => hne (by rw [heq]))
      (by rwa [show s(u₁, v₁) = s(v₁, u₁) from Sym2.eq_swap,
        show s(u₂, v₁) = s(v₁, u₂) from Sym2.eq_swap] at hx)

/-- Unordered pairs of distinct crossing edges of `G` in a straight-line drawing `D`. -/
public noncomputable def StraightLineDrawing.crossingPairs {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) :
    Finset (Sym2 (Sym2 V)) :=
  let E := G.edgeFinset
  letI := Classical.propDecidable
  E.sym2.filter fun p =>
    Sym2.lift ⟨fun e₁ e₂ => e₁ ≠ e₂ ∧ D.Crosses e₁ e₂,
      fun a b => propext ⟨fun h => ⟨h.1.symm, (D.crosses_symm a b).mp h.2⟩,
        fun h => ⟨h.1.symm, (D.crosses_symm b a).mp h.2⟩⟩⟩ p

@[simp]
public theorem StraightLineDrawing.mem_crossingPairs_mk {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) :
    s(e₁, e₂) ∈ D.crossingPairs ↔
      e₁ ∈ G.edgeFinset ∧ e₂ ∈ G.edgeFinset ∧ e₁ ≠ e₂ ∧ D.Crosses e₁ e₂ := by
  rw [crossingPairs]
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, Sym2.lift_mk, and_assoc]

/-- Number of crossings in a straight-line drawing `D`. -/
public noncomputable def StraightLineDrawing.crossingCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) : ℕ :=
  D.crossingPairs.card

public theorem StraightLineDrawing.crossingCount_eq_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) :
    D.crossingCount = D.crossingPairs.card := by
  rw [crossingCount]

/-- A straight-line drawing has zero crossings iff no two distinct edges cross. -/
public theorem StraightLineDrawing.crossingCount_eq_zero_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) :
    D.crossingCount = 0 ↔
      ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeFinset → e₂ ∈ G.edgeFinset → e₁ ≠ e₂ → ¬ D.Crosses e₁ e₂ := by
  rw [crossingCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e₁ e₂ he₁ he₂ hne hcr
    exact h s(e₁, e₂) ((D.mem_crossingPairs_mk e₁ e₂).mpr ⟨he₁, he₂, hne, hcr⟩)
  · intro h p hp
    induction p using Sym2.ind with | _ e₁ e₂
    rcases (D.mem_crossingPairs_mk e₁ e₂).mp hp with ⟨he₁, he₂, hne, hcr⟩
    exact h he₁ he₂ hne hcr

/-- Restrict a straight-line drawing `D` of `G` to any subgraph `H ≤ G`. -/
public def StraightLineDrawing.ofLE {V : Type*} {G H : SimpleGraph V}
    (D : StraightLineDrawing V G) (hle : H ≤ G) : StraightLineDrawing V H where
  pos := D.pos
  inj := D.inj
  no_vertex_on_edge u v w huv := D.no_vertex_on_edge u v w (hle huv)

/-- Restrict a straight-line drawing `D` of `G` to the induced subgraph on `S : Finset V`. -/
public def StraightLineDrawing.induce {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) (S : Finset V) :
    StraightLineDrawing S (G.induce S) where
  pos v := D.pos v.val
  inj := fun _ _ h => Subtype.ext (D.inj h)
  no_vertex_on_edge u v w huv := D.no_vertex_on_edge u.val v.val w.val huv

/-- Vertex positions of `D.ofLE hle` agree with `D.pos`. -/
@[simp]
public theorem StraightLineDrawing.ofLE_pos {V : Type*} {G H : SimpleGraph V}
    (D : StraightLineDrawing V G) (hle : H ≤ G) (v : V) :
    (D.ofLE hle).pos v = D.pos v := by
  dsimp only [ofLE]

/-- Vertex positions of `D.induce S` agree with `D.pos` on the subtype `S`. -/
@[simp]
public theorem StraightLineDrawing.induce_pos {V : Type*} {G : SimpleGraph V}
    (D : StraightLineDrawing V G) (S : Finset V) (v : S) :
    (D.induce S).pos v = D.pos v.val := by
  dsimp only [induce]

/-! ### Section 2: Straight-line planar edge bound `e ≤ 3n - 6` and base crossing bound -/

section PlanarEuler

open scoped RealInnerProductSpace EuclideanGeometry

private noncomputable def zpos {V : Type*} (pos : V → ℝ × ℝ) (v : V) : ℂ :=
  ⟨(pos v).1, (pos v).2⟩

private def zcross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private def zdot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

private theorem zcross_self (a : ℂ) : zcross a a = 0 := by simp only [zcross]; ring

private theorem zcross_zero_right (a : ℂ) : zcross a 0 = 0 := by
  simp only [zcross, Complex.zero_re, Complex.zero_im, mul_zero, sub_self]

private theorem zcross_antisymm (a b : ℂ) : zcross b a = -zcross a b := by simp only [zcross]; ring

private theorem zcross_real_mul_left (r : ℝ) (a b : ℂ) :
    zcross ((r : ℂ) * a) b = r * zcross a b := by
  simp only [zcross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

private theorem zcross_real_mul_right (r : ℝ) (a b : ℂ) :
    zcross a ((r : ℂ) * b) = r * zcross a b := by
  simp only [zcross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

private theorem zcross_sub_swap (a b c : ℂ) :
    zcross (a - b) (c - b) = -zcross (b - a) (c - a) := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

private theorem zcross_eq_cross2 {V : Type*} (pos : V → ℝ × ℝ) (u v w : V) :
    zcross (zpos pos v - zpos pos u) (zpos pos w - zpos pos u) =
      cross2 (sub2 (pos v) (pos u)) (sub2 (pos w) (pos u)) := by
  simp [zcross, zpos, cross2, sub2]

private theorem zpos_inj {V : Type*} {pos : V → ℝ × ℝ} (hinj : Function.Injective pos) :
    Function.Injective (zpos pos) := by
  intro u v h
  apply hinj
  ext <;> [exact congrArg Complex.re h; exact congrArg Complex.im h]

private theorem zcross_div {a b : ℂ} (ha : a ≠ 0) : (b / a).im = zcross a b / ‖a‖ ^ 2 := by
  have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [Complex.div_im, hns]
  simp only [zcross]
  field_simp

private theorem zdot_div {a b : ℂ} (ha : a ≠ 0) : (b / a).re = zdot a b / ‖a‖ ^ 2 := by
  have hns : Complex.normSq a = ‖a‖ ^ 2 := Complex.normSq_eq_norm_sq a
  have hne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  rw [Complex.div_re, hns]
  simp only [zdot]
  field_simp

private theorem zinner_eq_zdot (a b : ℂ) : ⟪a, b⟫ = zdot a b := by
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, zdot]
  ring

private theorem angle_eq_arg_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 ≤ zcross a b) :
    InnerProductGeometry.angle a b = Complex.arg (b / a) := by
  have hba : b / a ≠ 0 := div_ne_zero hb ha
  have him : 0 ≤ (b / a).im := by
    rw [zcross_div ha]
    exact div_nonneg hc (sq_nonneg _)
  rw [Complex.arg_of_im_nonneg_of_ne_zero him hba, InnerProductGeometry.angle,
    zinner_eq_zdot, zdot_div ha, norm_div]
  congr 1
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  field_simp

private noncomputable def dirAngle (d₀ x : ℂ) : ℝ :=
  let θ := Complex.arg (x / d₀)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

private theorem dirAngle_mem_Ico (d₀ x : ℂ) : dirAngle d₀ x ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [dirAngle]
  split_ifs with h
  · exact ⟨h, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · have := Complex.neg_pi_lt_arg (x / d₀)
    exact ⟨by linarith, by linarith [not_le.mp h]⟩

private theorem dirAngle_coe_angle (d₀ x : ℂ) :
    ((dirAngle d₀ x : ℝ) : Real.Angle) = (Complex.arg (x / d₀) : Real.Angle) := by
  dsimp only [dirAngle]
  split_ifs <;> simp [Real.Angle.coe_add]

private theorem real_eq_zero_of_coe_angle_eq_zero {x : ℝ}
    (hcoe : (x : Real.Angle) = 0) (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) :
    x = 0 := by
  rcases Real.Angle.coe_eq_zero_iff.mp hcoe with ⟨k, hk⟩
  have hmul : (k : ℝ) * (2 * Real.pi) = x := by rwa [zsmul_eq_mul] at hk
  have hk0 : k = 0 := by
    by_contra hne0
    rcases Int.lt_or_lt_of_ne hne0 with hkneg | hkpos
    · cast_nlinarith only [hkneg, hmul, hlo, Real.pi_pos]
    · cast_nlinarith only [hkpos, hmul, hhi, Real.pi_pos]
  subst k
  rw [Int.cast_zero, zero_mul] at hmul
  exact hmul.symm

private theorem angle_eq_dirAngle_sub {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < zcross a b) :
    InnerProductGeometry.angle a b =
      if dirAngle d₀ a < dirAngle d₀ b then dirAngle d₀ b - dirAngle d₀ a
      else dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a := by
  have him_pos : 0 < (b / a).im := by
    rw [zcross_div ha]
    exact div_pos hc (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha))
  have harg_pos : 0 < Complex.arg (b / a) := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) ?_
    intro h0
    have hzero := (Complex.arg_eq_zero_iff.mp h0.symm).2
    linarith
  have harg_lt : Complex.arg (b / a) < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
  have hang : InnerProductGeometry.angle a b = Complex.arg (b / a) :=
    angle_eq_arg_div ha hb hc.le
  have hcoe : ((dirAngle d₀ b - dirAngle d₀ a : ℝ) : Real.Angle) =
      (Complex.arg (b / a) : Real.Angle) := by
    rw [Real.Angle.coe_sub, dirAngle_coe_angle, dirAngle_coe_angle,
      ← Complex.arg_div_coe_angle (div_ne_zero hb hd) (div_ne_zero ha hd),
      div_div_div_cancel_right₀ hd]
  have hne : dirAngle d₀ a ≠ dirAngle d₀ b := by
    intro heq
    have h0 : (Complex.arg (b / a) : Real.Angle) = 0 := by
      rw [← hcoe, heq, sub_self, Real.Angle.coe_zero]
    have harg0 := real_eq_zero_of_coe_angle_eq_zero h0 (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    linarith
  have hma := dirAngle_mem_Ico d₀ a
  have hmb := dirAngle_mem_Ico d₀ b
  rw [hang]
  split_ifs with hlt
  · have hmod : (((dirAngle d₀ b - dirAngle d₀ a) - Complex.arg (b / a) : ℝ) : Real.Angle) = 0 :=
      by rw [Real.Angle.coe_sub, hcoe, sub_self]
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [hma.2, hmb.1, Real.pi_pos]) (by linarith [hma.1, hmb.2, Real.pi_pos])
    linarith
  · have hgt : dirAngle d₀ b < dirAngle d₀ a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hmod :
        (((dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a) - Complex.arg (b / a) : ℝ) : Real.Angle) =
          0 := by
      rw [Real.Angle.coe_sub,
        show dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a =
          (dirAngle d₀ b - dirAngle d₀ a) + 2 * Real.pi by ring,
        Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, hcoe, sub_self]
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [hma.2, hmb.1, Real.pi_pos]) (by linarith [hma.1, hmb.2, Real.pi_pos])
    linarith

private theorem telescoping_cycle_angle_sum {d : ℕ} (hd3 : 3 ≤ d) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
    (xs : Fin d → ℂ) (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin d, i < j → dirAngle d₀ (xs i) < dirAngle d₀ (xs j))
    (hc : ∀ i : Fin d, 0 < zcross (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    ∑ i : Fin d,
        InnerProductGeometry.angle (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.pi := by
  have hd_pos : 0 < d := by omega
  let nextIdx : Fin d → Fin d := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩
  let g : ℕ → ℝ := fun j =>
    if hj : j < d then dirAngle d₀ (xs ⟨j, hj⟩) else dirAngle d₀ (xs ⟨0, hd_pos⟩)
  have hterm (i : Fin d) :
      InnerProductGeometry.angle (xs i) (xs (nextIdx i)) =
        (g (i.val + 1) - g i.val) + if i.val + 1 = d then 2 * Real.pi else 0 := by
    rw [angle_eq_dirAngle_sub hd₀ (hne i) (hne (nextIdx i)) (hc i)]
    by_cases hlt : i.val + 1 < d
    · have hmod : nextIdx i = ⟨i.val + 1, hlt⟩ := by
        ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt hlt
      have hcmp : dirAngle d₀ (xs i) < dirAngle d₀ (xs (nextIdx i)) :=
        hmono i (nextIdx i) (by rw [hmod, Fin.lt_def]; exact Nat.lt_succ_self i.val)
      rw [ite_eq_left hcmp, ite_eq_right (by omega)]
      simp only [g, dite_eq_left i.isLt, dite_eq_left hlt, hmod, Fin.eta, add_zero]
    · have heq : i.val + 1 = d := by omega
      have hnext0 : nextIdx i = ⟨0, hd_pos⟩ := by
        ext; dsimp [nextIdx]; simp [heq]
      have h0lt : (⟨0, hd_pos⟩ : Fin d) < i := by
        rw [Fin.lt_def]; dsimp only; omega
      have hnot : ¬ dirAngle d₀ (xs i) < dirAngle d₀ (xs (nextIdx i)) := by
        rw [hnext0]
        exact (hmono ⟨0, hd_pos⟩ i h0lt).not_gt
      rw [ite_eq_right hnot, ite_eq_left heq, hnext0]
      simp only [g, dite_eq_left i.isLt, dite_eq_right (by omega : ¬ i.val + 1 < d), Fin.eta]
      ring
  have hpi : ∑ j ∈ Finset.range d, (if j + 1 = d then 2 * Real.pi else 0) = 2 * Real.pi := by
    rw [Finset.sum_eq_single (d - 1)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hbne
      exact ite_eq_right (by omega)
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  calc
    ∑ i : Fin d, InnerProductGeometry.angle (xs i) (xs (nextIdx i))
        = ∑ i : Fin d, ((g (i.val + 1) - g i.val) + if i.val + 1 = d then 2 * Real.pi else 0) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ j ∈ Finset.range d, (g (j + 1) - g j)) +
          ∑ j ∈ Finset.range d, (if j + 1 = d then 2 * Real.pi else 0) := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => g (j + 1) - g j) d,
            Fin.sum_univ_eq_sum_range (fun j => if j + 1 = d then 2 * Real.pi else 0) d]
    _ = (g d - g 0) + 2 * Real.pi := by
          rw [Finset.sum_range_sub g d, hpi]
    _ = 2 * Real.pi := by
          dsimp only [g]
          rw [dite_eq_right (lt_irrefl d), dite_eq_left hd_pos]
          ring

private theorem telescoping_arc_angle_sum {m : ℕ} (xs : Fin (m + 1) → ℂ)
    (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin (m + 1), i < j → dirAngle (xs 0) (xs i) < dirAngle (xs 0) (xs j))
    (hc : ∀ j : Fin m, 0 < zcross (xs j.castSucc) (xs j.succ))
    (hend : 0 ≤ zcross (xs 0) (xs (Fin.last m))) :
    ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
      InnerProductGeometry.angle (xs 0) (xs (Fin.last m)) := by
  let d₀ := xs 0
  have hd₀ : d₀ ≠ 0 := hne 0
  let g : ℕ → ℝ := fun k =>
    if hk : k ≤ m then dirAngle d₀ (xs ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  have hterm (j : Fin m) :
      InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) = g (j.val + 1) - g j.val := by
    rw [angle_eq_dirAngle_sub hd₀ (hne j.castSucc) (hne j.succ) (hc j)]
    have hcmp : dirAngle d₀ (xs j.castSucc) < dirAngle d₀ (xs j.succ) :=
      hmono j.castSucc j.succ Fin.castSucc_lt_succ
    rw [ite_eq_left hcmp]
    have h1 : j.val ≤ m := j.isLt.le
    have h2 : j.val + 1 ≤ m := j.isLt
    dsimp only [g]
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  have hsum :
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
        dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ d₀ := by
    calc
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ)
          = ∑ j : Fin m, (g (j.val + 1) - g j.val) := Finset.sum_congr rfl fun j _ => hterm j
      _ = ∑ k ∈ Finset.range m, (g (k + 1) - g k) :=
          Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) m
      _ = g m - g 0 := Finset.sum_range_sub g m
      _ = dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ d₀ := by
          dsimp only [g]
          rw [dite_eq_left (le_refl m), dite_eq_left (Nat.zero_le m)]
          rfl
  have hdir0 : dirAngle d₀ d₀ = 0 := by
    simp [dirAngle, div_self hd₀]
  have hdirEnd :
      dirAngle d₀ (xs (Fin.last m)) = InnerProductGeometry.angle d₀ (xs (Fin.last m)) := by
    have hang := angle_eq_arg_div hd₀ (hne (Fin.last m)) hend
    have hnonneg : 0 ≤ Complex.arg (xs (Fin.last m) / d₀) := by
      rw [← hang]
      exact InnerProductGeometry.angle_nonneg _ _
    rw [hang]
    simp [dirAngle, hnonneg]
  rw [hsum, hdir0, hdirEnd, sub_zero]

private theorem edgeCount_le_three_mul_sub_six_of_collinear {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hn : 3 ≤ Fintype.card V)
    (hcol : ∀ u v w : V,
      cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos w) (D.pos u)) = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  have h2 : 1 < Fintype.card V := by omega
  rcases Fintype.exists_pair_of_one_lt_card h2 with ⟨u₀, u₁, hne01⟩
  have hab : D.pos u₀ ≠ D.pos u₁ := fun h => hne01 (D.inj h)
  let coord : V → ℝ := fun v => lineCoord (D.pos u₀) (D.pos u₁) (D.pos v)
  have hrepr (v : V) :
      D.pos v = ((D.pos u₀).1 + coord v * ((D.pos u₁).1 - (D.pos u₀).1),
        (D.pos u₀).2 + coord v * ((D.pos u₁).2 - (D.pos u₀).2)) :=
    line_coord_repr hab (hcol u₀ u₁ v)
  have hcoord_inj : Function.Injective coord := fun v w hvw => D.inj (by rw [hrepr v, hrepr w, hvw])
  let below : V → Finset V := fun v => Finset.univ.filter fun u => coord u < coord v
  let rk : V → Fin (Fintype.card V) := fun v =>
    ⟨(below v).card, by
      have hss : below v ⊆ Finset.univ.erase v := fun u hu => Finset.mem_erase.mpr
        ⟨fun h => by subst h; exact (Finset.mem_filter.mp hu).2.false, Finset.mem_univ _⟩
      have := Finset.mem_univ v
      rw [← Finset.card_univ]
      finset_card⟩
  have hrk_lt {u v : V} (hlt : coord u < coord v) : rk u < rk v :=
    Fin.lt_def.mpr <| Finset.card_lt_card <| Finset.ssubset_iff_of_subset
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt⟩)
      |>.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hrk_inj : Function.Injective rk := fun u v huv =>
    (lt_trichotomy (coord u) (coord v)).elim (fun h => False.elim ((hrk_lt h).ne huv))
      (fun h => h.elim (fun he => hcoord_inj he) (fun h => False.elim ((hrk_lt h).ne huv.symm)))
  have hadj_succ {u v : V} (hadj : G.Adj u v) (huv : rk u < rk v) :
      (rk u).val + 1 = (rk v).val := by
    by_contra hne
    have hlt_coord : coord u < coord v := by
      by_contra hle
      rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | heq
      · exact (hrk_lt hgt).not_gt huv
      · exact hadj.ne (hcoord_inj heq.symm)
    have hsub : insert u (below u) ⊆ below v := fun x hx =>
      (Finset.mem_insert.mp hx).elim
        (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hlt_coord⟩)
        (fun hx => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hlt_coord⟩)
    have hpos_sdiff : 0 < (below v \ insert u (below u)).card := by
      have hu : u ∉ below u := fun h => lt_irrefl _ (Finset.mem_filter.mp h).2
      have h1 : (below u).card < (below v).card := huv
      have h2 : (below u).card + 1 ≠ (below v).card := hne
      finset_card
    rcases Finset.card_pos.mp hpos_sdiff with ⟨x, hx⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxv, hxu⟩
    have hxv' : coord x < coord v := (Finset.mem_filter.mp hxv).2
    have hux : coord u < coord x := lt_of_le_of_ne
      (not_lt.mp fun h =>
        hxu (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      (fun heq => hxu (Finset.mem_insert.mpr (Or.inl (hcoord_inj heq.symm))))
    have hseg : D.pos x ∈ openSegment ℝ (D.pos u) (D.pos v) := by
      let t : ℝ := (coord x - coord u) / (coord v - coord u)
      have hden : 0 < coord v - coord u := sub_pos.mpr hlt_coord
      refine mem_openSegment_prod_iff.mpr ⟨t, div_pos (sub_pos.mpr hux) hden,
        (div_lt_one hden).mpr (sub_lt_sub_right hxv' _), ?_⟩
      rw [hrepr u, hrepr v, hrepr x]; dsimp only [t]
      ext <;> dsimp only <;> field_simp [hden.ne'] <;> ring
    exact D.no_vertex_on_edge u v x hadj hseg
  let pairs := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2 ∧ (rk p.1).val + 1 = (rk p.2).val
  have hsub_img : G.edgeFinset ⊆ pairs.image fun p => s(p.1, p.2) := by
    intro e he
    induction e using Sym2.ind with | _ u v
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne (fun h => hadj.ne (hrk_inj h)) with hlt | hgt
    · exact Finset.mem_image.mpr
        ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hadj_succ hadj hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hadj_succ hadj.symm hgt⟩,
          Sym2.eq_swap⟩
  have hpairs_le : pairs.card ≤ Fintype.card V - 1 := by
    have hinj : Set.InjOn (fun p : V × V => (rk p.1).val) pairs := fun p hp q hq heq => by
      have hp' := (Finset.mem_filter.mp hp).2; have hq' := (Finset.mem_filter.mp hq).2
      have h1 : p.1 = q.1 := hrk_inj (Fin.ext heq)
      exact Prod.ext h1 (hrk_inj (Fin.ext (by rw [← hp'.2, ← hq'.2, h1])))
    have hmap : pairs.image (fun p : V × V => (rk p.1).val) ⊆
        Finset.range (Fintype.card V - 1) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by have := (rk p.2).isLt; omega)
    calc
      pairs.card = (pairs.image fun p : V × V => (rk p.1).val).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Fintype.card V - 1)).card := Finset.card_le_card hmap
      _ = Fintype.card V - 1 := Finset.card_range _
  finset_card [hsub_img, hpairs_le, hn]

private theorem crossingCount_eq_zero_iff_disjoint {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) :
    D.crossingCount = 0 ↔
      ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)) := by
  rw [StraightLineDrawing.crossingCount_eq_card, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty u₁ v₁ u₂ v₂ h1 h2 hne
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro q hq
    apply hempty s(s(u₁, v₁), s(u₂, v₂))
    rw [StraightLineDrawing.mem_crossingPairs_mk]
    exact ⟨G.mem_edgeFinset.mpr h1, G.mem_edgeFinset.mpr h2, hne, q, hq⟩
  · intro hdisj p hp
    induction p using Sym2.ind with | _ e₁ e₂
    rw [StraightLineDrawing.mem_crossingPairs_mk] at hp
    rcases hp with ⟨he₁, he₂, hne, hc⟩
    induction e₁ using Sym2.ind with | _ u₁ v₁
    induction e₂ using Sym2.ind with | _ u₂ v₂
    have h1 : G.Adj u₁ v₁ := by simpa using he₁
    have h2 : G.Adj u₂ v₂ := by simpa using he₂
    have hnd := Set.not_disjoint_iff.mpr hc
    exact hnd (hdisj u₁ v₁ u₂ v₂ h1 h2 hne)

private theorem exists_max_crossingFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) :
    ∃ (H : SimpleGraph V) (DH : StraightLineDrawing V H),
      G ≤ H ∧ DH.pos = D.pos ∧
        (∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂))) ∧
        ∀ u v : V, u ≠ v → ¬ H.Adj u v →
          (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
          (∃ a b : V, H.Adj a b ∧
            ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v))
                (openSegment ℝ (D.pos a) (D.pos b))) := by
  classical
  let nonAdjCount : SimpleGraph V → ℕ := fun H =>
    (@Finset.filter (V × V) (fun p => ¬ H.Adj p.1 p.2)
      (fun _ => Classical.propDecidable _) Finset.univ).card
  have step : ∀ k : ℕ, ∀ (H : SimpleGraph V),
      G ≤ H →
      (∀ u v w : V, H.Adj u v → D.pos w ∉ openSegment ℝ (D.pos u) (D.pos v)) →
      (∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂))) →
      nonAdjCount H ≤ k →
      ∃ H' : SimpleGraph V,
        G ≤ H' ∧
        (∀ u v w : V, H'.Adj u v → D.pos w ∉ openSegment ℝ (D.pos u) (D.pos v)) ∧
        (∀ u₁ v₁ u₂ v₂ : V, H'.Adj u₁ v₁ → H'.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂))) ∧
        ∀ u v : V, u ≠ v → ¬ H'.Adj u v →
          (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
          (∃ a b : V, H'.Adj a b ∧
            ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v))
                (openSegment ℝ (D.pos a) (D.pos b))) := by
    intro k
    induction k with
    | zero =>
      intro H hGH hnov hdisj hrem
      refine ⟨H, hGH, hnov, hdisj, fun u v _ hnadj => False.elim ?_⟩
      have hle0 : nonAdjCount H = 0 := by omega
      have hnot := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp hle0) (u, v)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact hnot hnadj
    | succ k ih =>
      intro H hGH hnov hdisj hrem
      by_cases hex : ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧
          (¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∧
          (¬ ∃ a b : V, H.Adj a b ∧
            ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b)))
      · rcases hex with ⟨u, v, hne, hnadj, hnov_uv, hnod_uv⟩
        let H1 : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
        have hH1_adj (x y : V) : H1.Adj x y ↔ H.Adj x y ∨ s(x, y) = s(u, v) := by
          simp only [H1, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
            ne_eq]
          refine ⟨fun h => h.elim Or.inl (fun h' => Or.inr h'.1), fun h => h.elim Or.inl fun h' =>
            Or.inr ⟨h', fun hxy => hne ?_⟩⟩
          subst hxy
          exact (Sym2.eq_iff.mp h').elim (fun ⟨h1, h2⟩ => h1.symm.trans h2)
            (fun ⟨h1, h2⟩ => h2.symm.trans h1)
        have hHH1 : H ≤ H1 := le_sup_left
        have hnov1 : ∀ x y w : V, H1.Adj x y → D.pos w ∉ openSegment ℝ (D.pos x) (D.pos y) := by
          intro x y w hxy hwseg
          rcases (hH1_adj x y).mp hxy with hadj | heq
          · exact hnov x y w hadj hwseg
          · have hw_uv : D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v) :=
              (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hwseg)
                (fun ⟨h1, h2⟩ => openSegment_symm ℝ (D.pos v) (D.pos u) ▸ h1 ▸ h2 ▸ hwseg)
            by_cases hwu : w = u
            · exact hne (D.inj (left_mem_openSegment_iff.mp (hwu ▸ hw_uv)))
            · by_cases hwv : w = v
              · exact hne (D.inj (right_mem_openSegment_iff.mp (hwv ▸ hw_uv)))
              · exact hnov_uv ⟨w, hwu, hwv, hw_uv⟩
        have hdisj_new : ∀ {a b x y : V}, H.Adj a b → s(x, y) = s(u, v) →
            Disjoint (openSegment ℝ (D.pos a) (D.pos b)) (openSegment ℝ (D.pos x) (D.pos y)) :=
          fun hab heq => by_contra fun hnd => hnod_uv ⟨_, _, hab, fun hd => hnd <|
            (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hd.symm)
              (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ (openSegment_symm ℝ (D.pos u) (D.pos v) ▸ hd).symm)⟩
        have hdisj1 : ∀ x₁ y₁ x₂ y₂ : V, H1.Adj x₁ y₁ → H1.Adj x₂ y₂ →
            s(x₁, y₁) ≠ s(x₂, y₂) →
            Disjoint (openSegment ℝ (D.pos x₁) (D.pos y₁))
              (openSegment ℝ (D.pos x₂) (D.pos y₂)) := by
          intro x₁ y₁ x₂ y₂ h1 h2 hne12
          rcases (hH1_adj x₁ y₁).mp h1 with h1' | heq1 <;>
            rcases (hH1_adj x₂ y₂).mp h2 with h2' | heq2
          · exact hdisj x₁ y₁ x₂ y₂ h1' h2' hne12
          · exact hdisj_new h1' heq2
          · exact (hdisj_new h2' heq1).symm
          · exact (hne12 (heq1.trans heq2.symm)).elim
        have hlt_miss : nonAdjCount H1 < nonAdjCount H := by
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact fun hadj => hp (hHH1 hadj)) |>.mpr ⟨(u, v), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hnadj, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
              exact (hH1_adj u v).mpr (Or.inr rfl)⟩)
        exact ih H1 (hGH.trans hHH1) hnov1 hdisj1 (by omega)
      · push Not at hex
        refine ⟨H, hGH, hnov, hdisj, fun u v hne hnadj => ?_⟩
        by_cases hw : ∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)
        · exact Or.inl hw
        · exact Or.inr (hex u v hne hnadj (by push Not at hw; exact hw))
  rcases step (nonAdjCount G) G le_rfl D.no_vertex_on_edge
      ((crossingCount_eq_zero_iff_disjoint D).mp hcr) le_rfl with
    ⟨H, hGH, hnov, hdisj, hmax⟩
  exact ⟨H, ⟨D.pos, D.inj, hnov⟩, hGH, rfl, hdisj, hmax⟩

private def openSegC (a b : ℂ) : Set ℂ :=
  { q | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b }

private theorem mem_openSegC_iff {a b q : ℂ} :
    q ∈ openSegC a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b :=
  Iff.rfl

private theorem openSegC_symm (a b : ℂ) : openSegC a b = openSegC b a := by
  ext q
  simp only [mem_openSegC_iff]
  constructor <;>
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith only [ht1], by linarith only [ht0], ?_⟩
    push_cast; ring

private theorem mem_openSegC_iff_openSegment (a b q : ℂ) :
    q ∈ openSegC a b ↔ (q.re, q.im) ∈ openSegment ℝ (a.re, a.im) (b.re, b.im) := by
  simp only [mem_openSegC_iff, mem_openSegment_prod_iff]
  constructor <;> rintro ⟨t, ht0, ht1, hq⟩ <;> refine ⟨t, ht0, ht1, ?_⟩
  · ext <;> simp only [hq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  · apply Complex.ext
    · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] using congrArg Prod.fst hq
    · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] using congrArg Prod.snd hq

private theorem zpos_mem_openSegC_iff {V : Type*} (pos : V → ℝ × ℝ) (a b q : V) :
    zpos pos q ∈ openSegC (zpos pos a) (zpos pos b) ↔ pos q ∈ openSegment ℝ (pos a) (pos b) :=
  mem_openSegC_iff_openSegment (zpos pos a) (zpos pos b) (zpos pos q)

private theorem left_notMem_openSegC {a b : ℂ} (hab : a ≠ b) : a ∉ openSegC a b := fun h =>
  hab <| by
    have h' := left_mem_openSegment_iff.mp ((mem_openSegC_iff_openSegment a b a).mp h)
    exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

private theorem right_notMem_openSegC {a b : ℂ} (hab : a ≠ b) : b ∉ openSegC a b := by
  rw [openSegC_symm]
  exact left_notMem_openSegC hab.symm

private theorem openSegC_left_sub {a b x : ℂ} (hx : x ∈ openSegC a b) :
    openSegC a x ⊆ openSegC a b := by
  rcases hx with ⟨tx, htx0, htx1, rfl⟩
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨s * tx, mul_pos hs0 htx0, by nlinarith only [hs0, hs1, htx0, htx1], ?_⟩
  push_cast; ring

private theorem zcross_of_mem_openSegC {a b q : ℂ} (hq : q ∈ openSegC a b) :
    zcross (b - a) (q - a) = 0 := by
  rcases hq with ⟨t, _, _, rfl⟩
  have hsub : (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) - a = (t : ℂ) * (b - a) := by
    push_cast; ring
  rw [hsub, zcross_real_mul_right, zcross_self, mul_zero]

private theorem zpos_notMem_openSegC_of_adj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) (z : V) :
    zpos D.pos z ∉ openSegC (zpos D.pos c) (zpos D.pos d) :=
  fun h => D.no_vertex_on_edge c d z hcd ((zpos_mem_openSegC_iff D.pos c d z).mp h)

private theorem not_eq_zpos_of_mem_openSegC {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) {r : ℂ}
    (hr : r ∈ openSegC (zpos D.pos c) (zpos D.pos d)) (z : V) : r ≠ zpos D.pos z :=
  fun hz => zpos_notMem_openSegC_of_adj D hcd z (hz ▸ hr)

private theorem midC_mem_openSegC (a b : ℂ) :
    ((1 / 2 : ℝ) : ℂ) * a + ((1 / 2 : ℝ) : ℂ) * b ∈ openSegC a b :=
  ⟨1 / 2, by norm_num, by norm_num, by push_cast; ring⟩

private theorem midC_ne_zpos {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {u v : V} (huv : H.Adj u v) (z : V) :
    ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v ≠ zpos D.pos z :=
  not_eq_zpos_of_mem_openSegC D huv (midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)) z

private theorem zcross_mid_left (u v x : ℂ) :
    zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) (x - u) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  have h : (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u = ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast; ring
  rw [h, zcross_real_mul_left]

private theorem zcross_mid_right (u v x : ℂ) :
    zcross (v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
      (x - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  simp only [zcross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem zcross_mid_zero (u v : ℂ) :
    zcross (v - u) ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) = 0 :=
  zcross_of_mem_openSegC (midC_mem_openSegC u v)

private theorem exists_mem_openSegC_of_not_disjoint {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {a b c d : V}
    (hnd : ¬ Disjoint (openSegment ℝ (D.pos a) (D.pos b)) (openSegment ℝ (D.pos c) (D.pos d))) :
    ∃ q : ℂ, q ∈ openSegC (zpos D.pos a) (zpos D.pos b) ∧
      q ∈ openSegC (zpos D.pos c) (zpos D.pos d) := by
  rcases Set.not_disjoint_iff.mp hnd with ⟨q_raw, hq1, hq2⟩
  exact ⟨⟨q_raw.1, q_raw.2⟩, (mem_openSegC_iff_openSegment _ _ _).mpr hq1,
    (mem_openSegC_iff_openSegment _ _ _).mpr hq2⟩

private theorem exists_oriented_edge_of_or {V : Type*} {H : SimpleGraph V} {p : V → ℂ}
    {P : V → Prop} {x y : V} {r : ℂ} (hor : P x ∨ P y) (hxy : H.Adj x y)
    (hr : r ∈ openSegC (p x) (p y)) :
    ∃ c d : V, P c ∧ H.Adj c d ∧ r ∈ openSegC (p c) (p d) :=
  hor.elim (fun hx => ⟨x, y, hx, hxy, hr⟩)
    (fun hy => ⟨y, x, hy, hxy.symm, openSegC_symm (p x) (p y) ▸ hr⟩)

private theorem mem_openSegC_or_of_collinear_inter {a b c d : ℂ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hcol : zcross (b - a) (c - a) = 0 ∧ zcross (b - a) (d - a) = 0)
    (hq : (openSegC a b ∩ openSegC c d).Nonempty) :
    c ∈ openSegC a b ∨ d ∈ openSegC a b ∨ a ∈ openSegC c d ∨ b ∈ openSegC c d := by
  have h1 : (a.re, a.im) ≠ (b.re, b.im) :=
    fun h => hab (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h2 : (c.re, c.im) ≠ (d.re, d.im) :=
    fun h => hcd (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h3 : ¬ (((a.re, a.im) = (c.re, c.im) ∧ (b.re, b.im) = (d.re, d.im)) ∨
      ((a.re, a.im) = (d.re, d.im) ∧ (b.re, b.im) = (c.re, c.im))) := by
    rintro (⟨hac, hbd⟩ | ⟨had, hbc⟩)
    · exact hne (Or.inl ⟨Complex.ext (congrArg Prod.fst hac) (congrArg Prod.snd hac),
        Complex.ext (congrArg Prod.fst hbd) (congrArg Prod.snd hbd)⟩)
    · exact hne (Or.inr ⟨Complex.ext (congrArg Prod.fst had) (congrArg Prod.snd had),
        Complex.ext (congrArg Prod.fst hbc) (congrArg Prod.snd hbc)⟩)
  have hc1 : cross2 (sub2 (b.re, b.im) (a.re, a.im)) (sub2 (c.re, c.im) (a.re, a.im)) = 0 := by
    simpa [cross2, sub2, zcross] using hcol.1
  have hc2 : cross2 (sub2 (b.re, b.im) (a.re, a.im)) (sub2 (d.re, d.im) (a.re, a.im)) = 0 := by
    simpa [cross2, sub2, zcross] using hcol.2
  have hq2 :
      (openSegment ℝ (a.re, a.im) (b.re, b.im) ∩
        openSegment ℝ (c.re, c.im) (d.re, d.im)).Nonempty := by
    rcases hq with ⟨q, hqa, hqc⟩
    exact ⟨(q.re, q.im), (mem_openSegC_iff_openSegment a b q).mp hqa,
      (mem_openSegC_iff_openSegment c d q).mp hqc⟩
  rcases mem_openSegment_or_of_collinear_inter h1 h2 h3 hc1 hc2 hq2 with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl ((mem_openSegC_iff_openSegment c d a).mpr h)))
  · exact Or.inr (Or.inr (Or.inr ((mem_openSegC_iff_openSegment c d b).mpr h)))
  · exact Or.inl ((mem_openSegC_iff_openSegment a b c).mpr h)
  · exact Or.inr (Or.inl ((mem_openSegC_iff_openSegment a b d).mpr h))

private theorem zcross_combo (u x y : ℂ) (t : ℝ) :
    zcross u (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * zcross u x + t * zcross u y := by
  simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  ring

private theorem zcross_sub_combo (a u x y : ℂ) (t : ℝ) :
    zcross u ((((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a) =
      (1 - t) * zcross u (x - a) + t * zcross u (y - a) := by
  have h1 : (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a =
      ((1 - t : ℝ) : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    push_cast; ring
  rw [h1, zcross_combo]

private def closedTri (a b c : ℂ) : Set ℂ :=
  { q | 0 ≤ zcross (b - a) (q - a) ∧ 0 ≤ zcross (c - b) (q - b) ∧
    0 ≤ zcross (a - c) (q - c) }

private theorem closedTri_rot {a b c q : ℂ} :
    q ∈ closedTri a b c ↔ q ∈ closedTri b c a :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩

private theorem closedTri_rot_eq (a b c : ℂ) : closedTri a b c = closedTri b c a :=
  Set.ext fun _ => closedTri_rot

private theorem zcross_tri_rot (a b c : ℂ) :
    zcross (c - b) (a - b) = zcross (b - a) (c - a) := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

private noncomputable def baryB (a b c q : ℂ) : ℝ :=
  zcross (q - a) (c - a) / zcross (b - a) (c - a)

private noncomputable def baryC (a b c q : ℂ) : ℝ :=
  zcross (b - a) (q - a) / zcross (b - a) (c - a)

private noncomputable def baryA (a b c q : ℂ) : ℝ :=
  1 - baryB a b c q - baryC a b c q

private theorem bary_mul (a b c q : ℂ) (hΔ : zcross (b - a) (c - a) ≠ 0) :
    baryA a b c q * zcross (b - a) (c - a) = zcross (c - b) (q - b) ∧
      baryB a b c q * zcross (b - a) (c - a) = zcross (a - c) (q - c) ∧
      baryC a b c q * zcross (b - a) (c - a) = zcross (b - a) (q - a) := by
  dsimp only [baryA, baryB, baryC]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hΔ]
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  · field_simp [hΔ]
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  · field_simp [hΔ]

private theorem bary_repr {a b c : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0) (q : ℂ) :
    q = (baryA a b c q : ℂ) * a + (baryB a b c q : ℂ) * b + (baryC a b c q : ℂ) * c := by
  dsimp only [baryA, baryB, baryC]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] <;>
    field_simp [hΔ] <;> simp only [zcross, Complex.sub_re, Complex.sub_im] <;> ring

private theorem mem_closedTri_iff_bary {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a)) :
    q ∈ closedTri a b c ↔ 0 ≤ baryA a b c q ∧ 0 ≤ baryB a b c q ∧ 0 ≤ baryC a b c q := by
  have hm := bary_mul a b c q hΔ.ne'
  simp only [closedTri, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(mul_nonneg_iff_of_pos_right hΔ).mp (hm.1.symm ▸ h2),
      (mul_nonneg_iff_of_pos_right hΔ).mp (hm.2.1.symm ▸ h3),
      (mul_nonneg_iff_of_pos_right hΔ).mp (hm.2.2.symm ▸ h1)⟩
  · rintro ⟨hA, hB, hC⟩
    exact ⟨hm.2.2 ▸ mul_nonneg hC hΔ.le, hm.1 ▸ mul_nonneg hA hΔ.le,
      hm.2.1 ▸ mul_nonneg hB hΔ.le⟩

private theorem bary_combo {a b c x y : ℂ} (t : ℝ) :
    baryA a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
        (1 - t) * baryA a b c x + t * baryA a b c y ∧
      baryB a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
        (1 - t) * baryB a b c x + t * baryB a b c y ∧
      baryC a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
        (1 - t) * baryC a b c x + t * baryC a b c y := by
  have hB : baryB a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * baryB a b c x + t * baryB a b c y := by
    dsimp only [baryB]
    have h1 : (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a =
        ((1 - t : ℝ) : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
      push_cast; ring
    rw [h1]
    simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
    ring
  have hC : baryC a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * baryC a b c x + t * baryC a b c y := by
    dsimp only [baryC]
    rw [zcross_sub_combo]
    ring
  refine ⟨?_, hB, hC⟩
  dsimp only [baryA]
  rw [hB, hC]
  ring

private theorem bary_self {a b c : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0) :
    (baryA a b c a = 1 ∧ baryB a b c a = 0 ∧ baryC a b c a = 0) ∧
    (baryA a b c b = 0 ∧ baryB a b c b = 1 ∧ baryC a b c b = 0) ∧
    (baryA a b c c = 0 ∧ baryB a b c c = 0 ∧ baryC a b c c = 1) := by
  dsimp only [baryA, baryB, baryC]
  have h01 : zcross (a - a) (c - a) = 0 := by
    rw [sub_self, zcross_antisymm, zcross_zero_right, neg_zero]
  have h02 : zcross (b - a) (a - a) = 0 := by rw [sub_self, zcross_zero_right]
  have hdiv : zcross (b - a) (c - a) / zcross (b - a) (c - a) = 1 := div_self hΔ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [h01, h02, zcross_self, zero_div, hdiv] <;> ring

private theorem bary_eq_a {a b c q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hB : baryB a b c q = 0) (hC : baryC a b c q = 0) : q = a := by
  nth_rw 1 [bary_repr hΔ q]
  rw [show baryA a b c q = 1 by dsimp only [baryA]; linarith only [hB, hC],
    hB, hC, Complex.ofReal_one, Complex.ofReal_zero]; ring

private theorem bary_eq_b {a b c q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hA : baryA a b c q = 0) (hC : baryC a b c q = 0) : q = b := by
  nth_rw 1 [bary_repr hΔ q]
  rw [hA, show baryB a b c q = 1 by dsimp only [baryA] at hA; linarith only [hA, hC],
    hC, Complex.ofReal_one, Complex.ofReal_zero]; ring

private theorem bary_eq_c {a b c q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hA : baryA a b c q = 0) (hB : baryB a b c q = 0) : q = c := by
  nth_rw 1 [bary_repr hΔ q]
  rw [hA, hB, show baryC a b c q = 1 by dsimp only [baryA] at hA; linarith only [hA, hB],
    Complex.ofReal_one, Complex.ofReal_zero]; ring

private theorem closedTri_self {a b c : ℂ} (hΔ : 0 ≤ zcross (b - a) (c - a)) :
    a ∈ closedTri a b c ∧ b ∈ closedTri a b c ∧ c ∈ closedTri a b c := by
  have hrot1 : zcross (c - b) (a - b) = zcross (b - a) (c - a) := zcross_tri_rot a b c
  have hrot2 : zcross (a - c) (b - c) = zcross (b - a) (c - a) := by
    rw [zcross_tri_rot, zcross_tri_rot]
  simp only [closedTri, Set.mem_ofPred_eq, sub_self, zcross_zero_right, zcross_self, le_refl,
    and_true, hrot1, hrot2, hΔ]

private theorem closedTri_convex {a b c x y : ℂ} (hx : x ∈ closedTri a b c)
    (hy : y ∈ closedTri a b c) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ closedTri a b c := by
  simp only [closedTri, Set.mem_ofPred_eq] at hx hy ⊢
  rw [zcross_sub_combo, zcross_sub_combo, zcross_sub_combo]
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  exact ⟨add_nonneg (mul_nonneg ht1' hx.1) (mul_nonneg ht0 hy.1),
    add_nonneg (mul_nonneg ht1' hx.2.1) (mul_nonneg ht0 hy.2.1),
    add_nonneg (mul_nonneg ht1' hx.2.2) (mul_nonneg ht0 hy.2.2)⟩

private theorem closedTri_subset_of_vertices {a b c x y z : ℂ}
    (hΔ : 0 < zcross (y - x) (z - x))
    (hx : x ∈ closedTri a b c) (hy : y ∈ closedTri a b c) (hz : z ∈ closedTri a b c) :
    closedTri x y z ⊆ closedTri a b c := by
  intro q hq
  rw [mem_closedTri_iff_bary hΔ] at hq
  have hsum : baryA x y z q + baryB x y z q + baryC x y z q = 1 := by
    dsimp only [baryA]; ring
  have hrep := bary_repr hΔ.ne' q
  rcases eq_or_lt_of_le hq.2.2 with hC0 | hCpos
  · have heq : q = ((1 - baryB x y z q : ℝ) : ℂ) * x + (baryB x y z q : ℂ) * y := by
      have hA : baryA x y z q = 1 - baryB x y z q := by linarith only [hsum, hC0]
      nth_rw 1 [hrep]; rw [← hC0, hA, Complex.ofReal_zero]; ring
    rw [heq]
    exact closedTri_convex hx hy hq.2.1 (by linarith only [hsum, hC0, hq.1])
  · rcases lt_or_eq_of_le (show baryC x y z q ≤ 1 by linarith only [hsum, hq.1, hq.2.1]) with
      hClt | hCeq
    · let s : ℝ := baryB x y z q / (1 - baryC x y z q)
      have hden : 0 < 1 - baryC x y z q := sub_pos.mpr hClt
      have hs0 : 0 ≤ s := div_nonneg hq.2.1 hden.le
      have hs1 : s ≤ 1 := by rw [div_le_one hden]; linarith only [hsum, hq.1]
      let mxy : ℂ := ((1 - s : ℝ) : ℂ) * x + (s : ℂ) * y
      have hmxy : mxy ∈ closedTri a b c := closedTri_convex hx hy hs0 hs1
      have heq : q = ((1 - baryC x y z q : ℝ) : ℂ) * mxy + (baryC x y z q : ℂ) * z := by
        nth_rw 1 [hrep]
        dsimp only [mxy, s, baryA]
        have hdenC : ((1 - baryC x y z q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
        push_cast at hdenC ⊢
        field_simp [hdenC]
        ring
      rw [heq]
      exact closedTri_convex hmxy hz hCpos.le hClt.le
    · have hqz : q = z := bary_eq_c hΔ.ne'
        (by linarith only [hsum, hCeq, hq.1, hq.2.1])
        (by linarith only [hsum, hCeq, hq.1, hq.2.1])
      rwa [hqz]

private theorem mem_openSegC_ac_of_bary_pos {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hB0 : baryB a b c q = 0) (hA : 0 < baryA a b c q) (hC : 0 < baryC a b c q) :
    q ∈ openSegC a c := by
  have hA' : baryA a b c q = 1 - baryC a b c q := by dsimp only [baryA]; linarith only [hB0]
  refine ⟨baryC a b c q, hC, by linarith only [hA, hA'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]; rw [hB0, hA', Complex.ofReal_zero]; ring

private theorem mem_openSegC_bc_of_bary_pos {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hA0 : baryA a b c q = 0) (hB : 0 < baryB a b c q) (hC : 0 < baryC a b c q) :
    q ∈ openSegC b c := by
  have hB' : baryB a b c q = 1 - baryC a b c q := by dsimp only [baryA] at hA0; linarith only [hA0]
  refine ⟨baryC a b c q, hC, by linarith only [hB, hB'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]; rw [hA0, hB', Complex.ofReal_zero]; ring

private theorem mem_openSegC_ab_of_bary_pos {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hC0 : baryC a b c q = 0) (hA : 0 < baryA a b c q) (hB : 0 < baryB a b c q) :
    q ∈ openSegC a b := by
  have hA' : baryA a b c q = 1 - baryB a b c q := by dsimp only [baryA]; linarith only [hC0]
  refine ⟨baryB a b c q, hB, by linarith only [hA, hA'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]; rw [hC0, hA', Complex.ofReal_zero]; ring

private theorem baryC_pos_of_not_edge_ab {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hqa : q ≠ a) (hqb : q ≠ b) (hqab : q ∉ openSegC a b) :
    0 < baryC a b c q := by
  have hb := (mem_closedTri_iff_bary hΔ).mp hq
  refine lt_of_le_of_ne hb.2.2 fun hC0 => ?_
  rcases eq_or_lt_of_le hb.2.1 with hB0 | hBpos
  · exact hqa (bary_eq_a hΔ.ne' hB0.symm hC0.symm)
  · rcases eq_or_lt_of_le hb.1 with hA0 | hApos
    · exact hqb (bary_eq_b hΔ.ne' hA0.symm hC0.symm)
    · exact hqab (mem_openSegC_ab_of_bary_pos hΔ hC0.symm hApos hBpos)

private theorem baryA_pos_of_not_edge_bc {a b c q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hqb : q ≠ b) (hqc : q ≠ c) (hqbc : q ∉ openSegC b c) :
    0 < baryA a b c q := by
  have heq : baryA a b c q = baryC b c a q := by
    have h1 := (bary_mul a b c q hΔ.ne').1
    have h2 := (bary_mul b c a q (zcross_tri_rot a b c ▸ hΔ.ne')).2.2
    rw [zcross_tri_rot a b c] at h2
    exact mul_right_cancel₀ hΔ.ne' (h1.trans h2.symm)
  exact heq ▸ baryC_pos_of_not_edge_ab (zcross_tri_rot a b c ▸ hΔ) (closedTri_rot.mp hq)
    hqb hqc hqbc

private theorem triExitRay {a b c q y : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hy : y ∉ closedTri a b c)
    (hqA : baryA a b c q = 0 → 0 ≤ baryA a b c y)
    (hqB : baryB a b c q = 0 → 0 ≤ baryB a b c y)
    (hqC : baryC a b c q = 0 → 0 ≤ baryC a b c y) :
    ∃ p ∈ openSegC q y,
      p ∈ openSegC a b ∨ p ∈ openSegC b c ∨ p ∈ openSegC a c ∨ p = a ∨ p = b ∨ p = c := by
  have hqb := (mem_closedTri_iff_bary hΔ).mp hq
  have hyn : ¬ (0 ≤ baryA a b c y ∧ 0 ≤ baryB a b c y ∧ 0 ≤ baryC a b c y) :=
    fun h => hy ((mem_closedTri_iff_bary hΔ).mpr h)
  let tOf (q0 y0 : ℝ) : ℝ := if y0 < 0 then q0 / (q0 - y0) else 2
  let tA := tOf (baryA a b c q) (baryA a b c y)
  let tB := tOf (baryB a b c q) (baryB a b c y)
  let tC := tOf (baryC a b c q) (baryC a b c y)
  let t := min tA (min tB tC)
  have ht_pos_of (q0 y0 : ℝ) (hq0 : 0 ≤ q0) (himp : q0 = 0 → 0 ≤ y0) : 0 < tOf q0 y0 := by
    dsimp only [tOf]
    split_ifs with hy0
    · exact div_pos (lt_of_le_of_ne hq0 fun h => by linarith [himp h.symm]) (by linarith)
    · norm_num
  have htpos : 0 < t := lt_min (ht_pos_of _ _ hqb.1 hqA)
    (lt_min (ht_pos_of _ _ hqb.2.1 hqB) (ht_pos_of _ _ hqb.2.2 hqC))
  have ht_lt1_of (q0 y0 : ℝ) (hq0 : 0 ≤ q0) (hy0 : y0 < 0) : tOf q0 y0 < 1 := by
    dsimp only [tOf]
    rw [ite_eq_left hy0, div_lt_one (by linarith)]
    linarith
  have htlt1 : t < 1 := by
    by_cases hA : baryA a b c y < 0
    · exact (min_le_left _ _).trans_lt (ht_lt1_of _ _ hqb.1 hA)
    · by_cases hB : baryB a b c y < 0
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (ht_lt1_of _ _ hqb.2.1 hB)
      · have hC : baryC a b c y < 0 :=
          by_contra fun hCn => hyn ⟨not_lt.mp hA, not_lt.mp hB, not_lt.mp hCn⟩
        exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (ht_lt1_of _ _ hqb.2.2 hC)
  let p : ℂ := ((1 - t : ℝ) : ℂ) * q + (t : ℂ) * y
  have hnonneg_of (q0 y0 : ℝ) (hq0 : 0 ≤ q0) (hle : t ≤ tOf q0 y0) :
      0 ≤ (1 - t) * q0 + t * y0 := by
    dsimp only [tOf] at hle
    by_cases hy0 : y0 < 0
    · rw [ite_eq_left hy0] at hle
      have : t * (q0 - y0) ≤ q0 := (le_div_iff₀ (by linarith)).mp hle
      linarith
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr htlt1.le) hq0)
        (mul_nonneg htpos.le (not_lt.mp hy0))
  have hp_bar := bary_combo (a := a) (b := b) (c := c) (x := q) (y := y) t
  have hpA : 0 ≤ baryA a b c p := hp_bar.1 ▸ hnonneg_of _ _ hqb.1 (min_le_left _ _)
  have hpB : 0 ≤ baryB a b c p :=
    hp_bar.2.1 ▸ hnonneg_of _ _ hqb.2.1 ((min_le_right _ _).trans (min_le_left _ _))
  have hpC : 0 ≤ baryC a b c p :=
    hp_bar.2.2 ▸ hnonneg_of _ _ hqb.2.2 ((min_le_right _ _).trans (min_le_right _ _))
  have hzero_of (q0 y0 : ℝ) (hq0 : 0 ≤ q0) (heq : t = tOf q0 y0) :
      (1 - t) * q0 + t * y0 = 0 := by
    dsimp only [tOf] at heq
    by_cases hy0 : y0 < 0
    · rw [ite_eq_left hy0] at heq
      have : t * (q0 - y0) = q0 := (eq_div_iff (by linarith only [hq0, hy0])).mp heq
      linarith only [this]
    · rw [ite_eq_right hy0] at heq
      linarith only [heq, htlt1]
  have hzero : baryA a b c p = 0 ∨ baryB a b c p = 0 ∨ baryC a b c p = 0 :=
    (min_choice tA (min tB tC)).elim
      (fun h1 => Or.inl (hp_bar.1.trans (hzero_of _ _ hqb.1 h1)))
      (fun h2 => (min_choice tB tC).elim
        (fun h2a => Or.inr (Or.inl (hp_bar.2.1.trans (hzero_of _ _ hqb.2.1 (h2.trans h2a)))))
        (fun h2b => Or.inr (Or.inr (hp_bar.2.2.trans (hzero_of _ _ hqb.2.2 (h2.trans h2b))))))
  refine ⟨p, ⟨t, htpos, htlt1, rfl⟩, ?_⟩
  rcases eq_or_lt_of_le hpA with hA0 | hApos
  · rcases eq_or_lt_of_le hpB with hB0 | hBpos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bary_eq_c hΔ.ne' hA0.symm hB0.symm)))))
    · rcases eq_or_lt_of_le hpC with hC0 | hCpos
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (bary_eq_b hΔ.ne' hA0.symm hC0.symm)))))
      · exact Or.inr (Or.inl (mem_openSegC_bc_of_bary_pos hΔ hA0.symm hBpos hCpos))
  · rcases eq_or_lt_of_le hpB with hB0 | hBpos
    · rcases eq_or_lt_of_le hpC with hC0 | hCpos
      · exact Or.inr (Or.inr (Or.inr (Or.inl (bary_eq_a hΔ.ne' hB0.symm hC0.symm))))
      · exact Or.inr (Or.inr (Or.inl (mem_openSegC_ac_of_bary_pos hΔ hB0.symm hApos hCpos)))
    · exact Or.inl (mem_openSegC_ab_of_bary_pos hΔ
        (hzero.resolve_left hApos.ne' |>.resolve_left hBpos.ne') hApos hBpos)

private theorem mem_openSegC_ac_sdiff {a b c p : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hp : p ∈ openSegC a c) : p ∈ closedTri a b c \ {a, b, c} := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hcom := bary_combo (a := a) (b := b) (c := c) (x := a) (y := c) t
  have hs := bary_self hΔ.ne'
  have hA : baryA a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = 1 - t := by
    rw [hcom.1, hs.1.1, hs.2.2.1]; ring
  have hB : baryB a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = 0 := by
    rw [hcom.2.1, hs.1.2.1, hs.2.2.2.1]; ring
  have hC : baryC a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = t := by
    rw [hcom.2.2, hs.1.2.2, hs.2.2.2.2]; ring
  refine ⟨(mem_closedTri_iff_bary hΔ).mpr ⟨by linarith, hB.symm.le, by rw [hC]; exact ht0.le⟩, ?_⟩
  rintro (heq | heq | heq)
  · have := congrArg (baryA a b c) heq; rw [hA, hs.1.1] at this; linarith
  · have := congrArg (baryB a b c) heq; rw [hB, hs.2.1.2.1] at this; linarith
  · have := congrArg (baryC a b c) heq; rw [hC, hs.2.2.2.2] at this; linarith

private theorem openSegC_left_sub_right {u v p : ℂ} (hp : p ∈ openSegC u v) :
    openSegC p v ⊆ openSegC u v := by
  rw [openSegC_symm u v, openSegC_symm p v]
  exact openSegC_left_sub (by rwa [openSegC_symm])

private theorem tri_baryB_zero_collinear_false {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hne_pair : ¬ ((a = x ∧ c = y) ∨ (a = y ∧ c = x)))
    (ha_not : a ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c}) (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hBx_zero : baryB a b c x = 0) (hBy_zero : baryB a b c y = 0)
    (hqac : q ∈ openSegC a c) (hqxy : q ∈ openSegC x y) : False := by
  have hc1 : zcross (c - a) (x - a) = 0 := by
    have := (bary_mul a b c x hΔ.ne').2.1
    rw [hBx_zero, zero_mul] at this
    simp only [zcross, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
  have hc2 : zcross (c - a) (y - a) = 0 := by
    have := (bary_mul a b c y hΔ.ne').2.1
    rw [hBy_zero, zero_mul] at this
    simp only [zcross, Complex.sub_re, Complex.sub_im] at this ⊢; linarith
  have hac_ne : a ≠ c := fun h => by subst h; simp [zcross] at hΔ
  rcases mem_openSegC_or_of_collinear_inter hac_ne hxy hne_pair ⟨hc1, hc2⟩ ⟨q, hqac, hqxy⟩
      with h | h | h | h
  · exact hx_not (mem_openSegC_ac_sdiff hΔ h)
  · exact hy_not (mem_openSegC_ac_sdiff hΔ h)
  · exact ha_not h
  · exact hc_not h

private theorem tri_cross_endpoints {a b c x y q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hxy : x ≠ y) (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c})
    (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b)
    (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqC : 0 < baryC a b c q)
    (hqxy : q ∈ openSegC x y) :
    x = a ∨ y = a ∨ x = c ∨ y = c := by
  by_contra ha
  have openSegC_left_endpoint_sub {u v p : ℂ} (hp : p ∈ openSegC u v) :
      openSegC p u ⊆ openSegC u v := by
    rintro w ⟨r, hr0, hr1, rfl⟩
    rcases hp with ⟨s, hs0, hs1, rfl⟩
    refine ⟨(1 - r) * s, mul_pos (sub_pos.mpr hr1) hs0,
      by nlinarith only [hs0, hs1, hr0, hr1], ?_⟩
    push_cast
    ring
  have hx0 : x ∉ closedTri a b c := fun hx => hx_not ⟨hx, by
    rintro (rfl | rfl | rfl)
    · exact ha (Or.inl rfl)
    · exact hxb rfl
    · exact ha (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hy0 : y ∉ closedTri a b c := fun hy => hy_not ⟨hy, by
    rintro (rfl | rfl | rfl)
    · exact ha (Or.inr (Or.inl rfl))
    · exact hyb rfl
    · exact ha (Or.inr (Or.inr (Or.inr rfl)))⟩
  have exit_on_seg {u v : ℂ} (hquv : q ∈ openSegC u v) (hsub : openSegC u v ⊆ openSegC x y)
      (hu0 : u ∉ closedTri a b c) (hBu : baryB a b c q = 0 → 0 ≤ baryB a b c u) :
      ∃ p ∈ openSegC q u, p ∈ openSegC a c := by
    rcases triExitRay hΔ hq_tri hu0 (fun hA0 => by linarith only [hA0, hqA]) hBu
        (fun hC0 => by linarith only [hC0, hqC]) with ⟨p, hpseg, hpcases⟩
    have hpxy : p ∈ openSegC x y := hsub (openSegC_left_endpoint_sub hquv hpseg)
    rcases hpcases with hp | hp | hp | rfl | rfl | rfl
    · exact (Set.disjoint_left.mp hdisjAB hpxy hp).elim
    · exact (Set.disjoint_left.mp hdisjBC hpxy hp).elim
    · exact ⟨p, hpseg, hp⟩
    · exact (ha_not hpxy).elim
    · exact (hb_not hpxy).elim
    · exact (hc_not hpxy).elim
  rcases hqxy with ⟨s0, hs00, hs01, hqs_eq⟩
  have hqxy' : q ∈ openSegC x y := ⟨s0, hs00, hs01, hqs_eq⟩
  have hqy : q ∈ openSegC y x := openSegC_symm x y ▸ hqxy'
  have hBc : baryB a b c q = (1 - s0) * baryB a b c x + s0 * baryB a b c y :=
    hqs_eq ▸ (bary_combo (a := a) (b := b) (c := c) (x := x) (y := y) s0).2.1
  have baryB_ac_zero {p : ℂ} (hp : p ∈ openSegC a c) : baryB a b c p = 0 := by
    rcases hp with ⟨t, _, _, rfl⟩
    have hcom := bary_combo (a := a) (b := b) (c := c) (x := a) (y := c) t
    have hs := bary_self hΔ.ne'
    rw [hcom.2.1, hs.1.2.1, hs.2.2.2.1]
    ring
  rcases eq_or_lt_of_le ((mem_closedTri_iff_bary hΔ).mp hq_tri).2.1 with hB0 | hBpos
  · have hqac : q ∈ openSegC a c := mem_openSegC_ac_of_bary_pos hΔ hB0.symm hqA hqC
    have hpos_contra {u v : ℂ} (hquv : q ∈ openSegC u v) (hsub : openSegC u v ⊆ openSegC x y)
        (hu0 : u ∉ closedTri a b c) (hBu : 0 < baryB a b c u) : False := by
      rcases exit_on_seg hquv hsub hu0 (fun _ => hBu.le) with ⟨p, ⟨r, hr0, _, rfl⟩, hpac⟩
      have hBp := (bary_combo (a := a) (b := b) (c := c) (x := q) (y := u) r).2.1
      rw [baryB_ac_zero hpac, ← hB0, mul_zero, zero_add] at hBp
      exact (mul_pos hr0 hBu).ne hBp
    rw [← hB0] at hBc
    rcases lt_trichotomy (baryB a b c x) 0 with hBx_neg | hBx_zero | hBx_pos
    · exact hpos_contra hqy (by rw [openSegC_symm]) hy0
        (by nlinarith only [hs00, hs01, hBx_neg, hBc])
    · have hBy_zero : baryB a b c y = 0 := by
        rw [hBx_zero, mul_zero, zero_add] at hBc
        exact (mul_eq_zero.mp hBc.symm).resolve_left hs00.ne'
      exact tri_baryB_zero_collinear_false hΔ hxy
        (fun h => h.elim (fun ⟨h1, _⟩ => ha (Or.inl h1.symm))
          (fun ⟨h1, _⟩ => ha (Or.inr (Or.inl h1.symm))))
        ha_not hc_not hx_not hy_not hBx_zero hBy_zero hqac hqxy'
    · exact hpos_contra hqxy' le_rfl hx0 hBx_pos
  · rcases exit_on_seg hqxy' le_rfl hx0 (fun h => (hBpos.ne' h).elim) with
      ⟨p₁, ⟨r1, hr10, _, hpe1⟩, hp1ac⟩
    rcases exit_on_seg hqy (by rw [openSegC_symm]) hy0 (fun h => (hBpos.ne' h).elim) with
      ⟨p₂, ⟨r2, hr20, _, hpe2⟩, hp2ac⟩
    have hB1 : (1 - (1 - r1) * s0) * baryB a b c x + ((1 - r1) * s0) * baryB a b c y = 0 := by
      have hp1_s : p₁ = ((1 - (1 - r1) * s0 : ℝ) : ℂ) * x + (((1 - r1) * s0 : ℝ) : ℂ) * y := by
        rw [hpe1, hqs_eq]
        push_cast
        ring
      rw [← (bary_combo _).2.1, ← hp1_s]
      exact baryB_ac_zero hp1ac
    have hB2 : (1 - ((1 - r2) * s0 + r2)) * baryB a b c x +
        ((1 - r2) * s0 + r2) * baryB a b c y = 0 := by
      have hp2_s : p₂ = ((1 - ((1 - r2) * s0 + r2) : ℝ) : ℂ) * x +
          (((1 - r2) * s0 + r2 : ℝ) : ℂ) * y := by
        rw [hpe2, hqs_eq]
        push_cast
        ring
      rw [← (bary_combo _).2.1, ← hp2_s]
      exact baryB_ac_zero hp2ac
    have hs12 : (1 - r1) * s0 < (1 - r2) * s0 + r2 := by nlinarith only [hs00, hs01, hr10, hr20]
    have hdiff : (((1 - r2) * s0 + r2) - (1 - r1) * s0) * (baryB a b c y - baryB a b c x) = 0 := by
      linarith only [hB1, hB2]
    have heq_xy : baryB a b c y = baryB a b c x := by
      rcases mul_eq_zero.mp hdiff with h | h <;> linarith only [h, hs12]
    have hBx0 : baryB a b c x = 0 := by
      rw [heq_xy] at hB1
      linarith only [hB1]
    rw [hBx0, heq_xy.trans hBx0] at hBc
    linarith only [hBc, hBpos]

private theorem ray_closest_vertex {V : Type*} (p : V → ℂ)
    (m : ℂ) (S : Finset V) (hm : ∀ v ∈ S, p v ≠ m) {w₀ : V} (hw₀ : w₀ ∈ S) :
    ∃ w ∈ S,
      0 < zdot (p w - m) (p w₀ - m) ∧
      zcross (p w - m) (p w₀ - m) = 0 ∧
      ∀ v ∈ S, p v ∉ openSegC m (p w) := by
  let R := S.filter fun v => 0 < zdot (p v - m) (p w₀ - m) ∧ zcross (p v - m) (p w₀ - m) = 0
  have hnorm_pos : ∀ z : ℂ, z ≠ 0 → 0 < z.re ^ 2 + z.im ^ 2 := fun z hz => by
    have h := Complex.normSq_pos.mpr hz
    rw [Complex.normSq_apply] at h
    linarith only [h, sq z.re, sq z.im]
  have hzd0 : 0 < zdot (p w₀ - m) (p w₀ - m) := by
    have h := hnorm_pos (p w₀ - m) (sub_ne_zero.mpr (hm w₀ hw₀))
    simp only [zdot]; linarith only [h, sq (p w₀ - m).re, sq (p w₀ - m).im]
  have hR_ne : R.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hzd0, zcross_self _⟩⟩
  rcases Finset.exists_min_image R (fun v => (p v - m).re ^ 2 + (p v - m).im ^ 2) hR_ne with
    ⟨w, hwR, hmin⟩
  have hw_mem := (Finset.mem_filter.mp hwR).1
  have hw_ray := (Finset.mem_filter.mp hwR).2
  refine ⟨w, hw_mem, hw_ray.1, hw_ray.2, fun v hvS hvseg => ?_⟩
  rcases hvseg with ⟨t, ht0, ht1, hv_eq⟩
  have hv_sub : p v - m = (t : ℂ) * (p w - m) := by rw [hv_eq]; push_cast; ring
  have hzd_v : 0 < zdot (p v - m) (p w₀ - m) := by
    rw [hv_sub]
    have : zdot ((t : ℂ) * (p w - m)) (p w₀ - m) = t * zdot (p w - m) (p w₀ - m) := by
      simp only [zdot, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero, zero_mul, add_zero]; ring
    rw [this]; exact mul_pos ht0 hw_ray.1
  have hzc_v : zcross (p v - m) (p w₀ - m) = 0 := by
    rw [hv_sub, zcross_real_mul_left, hw_ray.2, mul_zero]
  have hle := hmin v (Finset.mem_filter.mpr ⟨hvS, hzd_v, hzc_v⟩)
  have hsq_eq : (p v - m).re ^ 2 + (p v - m).im ^ 2 =
      t ^ 2 * ((p w - m).re ^ 2 + (p w - m).im ^ 2) := by
    rw [hv_sub]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, add_zero]; ring
  have hw_pos : 0 < (p w - m).re ^ 2 + (p w - m).im ^ 2 :=
    hnorm_pos (p w - m) (sub_ne_zero.mpr (hm w hw_mem))
  have ht2 : t ^ 2 < 1 := by nlinarith only [ht0, ht1]
  nlinarith only [hle, hsq_eq, hw_pos, ht2]

private noncomputable def edgeCrossParam {V : Type*} (p : V → ℂ) (a b : ℂ) (e : Sym2 V) : ℝ :=
  let f : V → V → ℝ := fun x y => zcross (p x - a) (p y - p x) / zcross (b - a) (p y - p x)
  Sym2.lift ⟨f, fun x y => by
    dsimp only [f]
    have h1 : zcross (p x - a) (p y - p x) = -zcross (p y - a) (p x - p y) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
    have h2 : zcross (b - a) (p y - p x) = -zcross (b - a) (p x - p y) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
    rw [h1, h2]; exact neg_div_neg_eq _ _⟩ e

private theorem edgeCrossParam_eq_of_mem_openSegC {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {a b q : ℂ} {x y : V} (hab : a ≠ b) (hxy : H.Adj x y)
    (hno_v : ∀ v : V, zpos D.pos v ∉ openSegC a b) (ha_not_v : ∀ v : V, a ≠ zpos D.pos v)
    (ha_no : a ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hb_no : b ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hqab : q ∈ openSegC a b) (hqxy : q ∈ openSegC (zpos D.pos x) (zpos D.pos y)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ∧
      t = edgeCrossParam (zpos D.pos) a b s(x, y) := by
  let p := zpos D.pos
  rcases hqab with ⟨t, ht0, ht1, rfl⟩
  rcases hqxy with ⟨s, hs0, hs1, hqs⟩
  have hlin : (t : ℂ) * (b - a) = (p x - a) + (s : ℂ) * (p y - p x) := by
    have h1 : (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) - a = (t : ℂ) * (b - a) := by
      push_cast
      ring
    have h2 : (((1 - s : ℝ) : ℂ) * p x + (s : ℂ) * p y) - a =
        (p x - a) + (s : ℂ) * (p y - p x) := by
      push_cast
      ring
    rw [← h1, hqs, h2]
  have hz_eq : t * zcross (b - a) (p y - p x) = zcross (p x - a) (p y - p x) := by
    have h0 := congrArg (fun z => zcross z (p y - p x)) hlin
    simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] at h0 ⊢
    linarith
  have hden_ne : zcross (b - a) (p y - p x) ≠ 0 := by
    intro hden0
    have hc1 : zcross (b - a) (p x - a) = 0 := by
      have h0 := congrArg (zcross (b - a)) hlin
      simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] at h0
      simp only [zcross] at hden0 ⊢
      linear_combination -h0 - s * hden0
    have hc2 : zcross (b - a) (p y - a) = 0 := by
      have hid : zcross (b - a) (p y - a) = zcross (b - a) (p x - a) + zcross (b - a) (p y - p x) :=
        by simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
      rw [hid, hc1, hden0, add_zero]
    have hne_pair : ¬ ((a = p x ∧ b = p y) ∨ (a = p y ∧ b = p x)) := by
      rintro (⟨hx, _⟩ | ⟨hy, _⟩)
      · exact ha_not_v x hx
      · exact ha_not_v y hy
    rcases mem_openSegC_or_of_collinear_inter hab (fun h => hxy.ne (zpos_inj D.inj h)) hne_pair
        ⟨hc1, hc2⟩ ⟨_, ⟨t, ht0, ht1, rfl⟩, hqs ▸ ⟨s, hs0, hs1, rfl⟩⟩ with h | h | h | h
    · exact hno_v x h
    · exact hno_v y h
    · exact ha_no h
    · exact hb_no h
  refine ⟨t, ht0, ht1, rfl, ?_⟩
  simp only [edgeCrossParam, Sym2.lift_mk]
  exact eq_div_of_mul_eq hden_ne hz_eq

private theorem first_edge_crossing {V : Type*} [Finite V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (a b : ℂ) (hab : a ≠ b)
    (hno_v : ∀ v : V, zpos D.pos v ∉ openSegC a b)
    (ha_not_v : ∀ v : V, a ≠ zpos D.pos v)
    (ha_no : ∀ x y : V, H.Adj x y →
      ¬ Disjoint (openSegC a b) (openSegC (zpos D.pos x) (zpos D.pos y)) →
      a ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hb_no : ∀ x y : V, H.Adj x y → b ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hex : ∃ x y : V, H.Adj x y ∧
      ¬ Disjoint (openSegC a b) (openSegC (zpos D.pos x) (zpos D.pos y))) :
    ∃ x₁ y₁ : V, ∃ r₁ : ℂ,
      H.Adj x₁ y₁ ∧
      r₁ ∈ openSegC a b ∧
      r₁ ∈ openSegC (zpos D.pos x₁) (zpos D.pos y₁) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC a r₁) (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let bad := H.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun x y => ¬ Disjoint (openSegC a b) (openSegC (p x) (p y)),
      fun x y => by simp only [openSegC_symm]⟩ e
  have hbad_ne : bad.Nonempty := by
    rcases hex with ⟨x, y, hxy, hnd⟩
    exact ⟨s(x, y), Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hxy, hnd⟩⟩
  rcases Finset.exists_min_image bad (edgeCrossParam p a b) hbad_ne with ⟨e₁, he₁, hmin⟩
  induction e₁ using Sym2.ind with | _ x₁ y₁
  have hmem₁ := Finset.mem_filter.mp he₁
  have hadj₁ : H.Adj x₁ y₁ := by simpa [SimpleGraph.mem_edgeFinset] using hmem₁.1
  rcases Set.not_disjoint_iff.mp hmem₁.2 with ⟨r₁, hr1ab, hr1xy⟩
  rcases edgeCrossParam_eq_of_mem_openSegC D hab hadj₁ hno_v ha_not_v
      (ha_no x₁ y₁ hadj₁ hmem₁.2) (hb_no x₁ y₁ hadj₁) hr1ab hr1xy with
    ⟨t₁, ht10, ht11, hr1_eq, ht1_par⟩
  refine ⟨x₁, y₁, r₁, hadj₁, hr1ab, hr1xy, fun c d hcd => ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro q ⟨⟨u, hu0, hu1, hq_eq⟩, hqcd⟩
  have hq_ab' : q = ((1 - u * t₁ : ℝ) : ℂ) * a + ((u * t₁ : ℝ) : ℂ) * b := by
    rw [hq_eq, hr1_eq]
    push_cast
    ring
  have hqab : q ∈ openSegC a b :=
    ⟨u * t₁, mul_pos hu0 ht10, by nlinarith only [hu0, hu1, ht10, ht11], hq_ab'⟩
  have hcd_nd : ¬ Disjoint (openSegC a b) (openSegC (p c) (p d)) :=
    Set.not_disjoint_iff.mpr ⟨q, hqab, hqcd⟩
  rcases edgeCrossParam_eq_of_mem_openSegC D hab hcd hno_v ha_not_v
      (ha_no c d hcd hcd_nd) (hb_no c d hcd) hqab hqcd with
    ⟨tc, _, _, hq_tc, htc_par⟩
  have htc_eq : tc = u * t₁ := by
    have h1 : (tc : ℂ) * (b - a) = q - a := by
      rw [hq_tc]
      push_cast
      ring
    have h2 : ((u * t₁ : ℝ) : ℂ) * (b - a) = q - a := by
      rw [hq_ab']
      push_cast
      ring
    have hdiff : ((tc - u * t₁ : ℝ) : ℂ) * (b - a) = 0 := by
      rw [Complex.ofReal_sub, sub_mul, h1, h2, sub_self]
    have hc0 : tc - u * t₁ = 0 :=
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hab.symm))
    linarith only [hc0]
  have hle := hmin s(c, d) (Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hcd, hcd_nd⟩)
  rw [← ht1_par, ← htc_par] at hle
  nlinarith only [hle, htc_eq, hu1, ht10]

private noncomputable def triSet (a b c : ℂ) : Set ℂ :=
  if 0 ≤ zcross (b - a) (c - a) then closedTri a b c else closedTri a c b

private theorem mem_triSet_self {a b c : ℂ} :
    a ∈ triSet a b c ∧ b ∈ triSet a b c ∧ c ∈ triSet a b c := by
  dsimp only [triSet]
  split_ifs with h
  · exact closedTri_self h
  · have h' : 0 ≤ zcross (c - a) (b - a) := by
      have : zcross (c - a) (b - a) = -zcross (b - a) (c - a) := by
        simp only [zcross]; ring
      linarith
    have hs := closedTri_self h'
    exact ⟨hs.1, hs.2.2, hs.2.1⟩

private theorem triSet_convex {a b c x y : ℂ} (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ triSet a b c := by
  dsimp only [triSet] at hx hy ⊢
  by_cases h : 0 ≤ zcross (b - a) (c - a)
  · rw [ite_eq_left h] at hx hy ⊢; exact closedTri_convex hx hy ht0 ht1
  · rw [ite_eq_right h] at hx hy ⊢; exact closedTri_convex hx hy ht0 ht1

private theorem triSet_subset_of_vertices {a b c x y z : ℂ} (hΔ : zcross (y - x) (z - x) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hz : z ∈ triSet a b c) :
    triSet x y z ⊆ triSet a b c := by
  have sub_tri : ∀ {u v : ℂ}, 0 < zcross (u - x) (v - x) →
      u ∈ triSet a b c → v ∈ triSet a b c → closedTri x u v ⊆ triSet a b c := by
    intro u v huv hu hv
    dsimp only [triSet] at hx hu hv ⊢
    by_cases h1 : 0 ≤ zcross (b - a) (c - a)
    · rw [ite_eq_left h1] at hx hu hv ⊢; exact closedTri_subset_of_vertices huv hx hu hv
    · rw [ite_eq_right h1] at hx hu hv ⊢; exact closedTri_subset_of_vertices huv hx hu hv
  dsimp only [triSet]
  by_cases h2 : 0 ≤ zcross (y - x) (z - x)
  · rw [ite_eq_left h2]; exact sub_tri (lt_of_le_of_ne h2 hΔ.symm) hy hz
  · rw [ite_eq_right h2]
    have h2' : 0 < zcross (z - x) (y - x) := by
      have : zcross (z - x) (y - x) = -zcross (y - x) (z - x) := by simp only [zcross]; ring
      linarith
    exact sub_tri h2' hz hy

private theorem not_c_mem_triSet_of_sub {a b c x y : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : zcross (x - a) (y - a) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hxc : x ≠ c) (hyc : y ≠ c) :
    c ∉ triSet a x y := by
  have lt1_of_triSet : ∀ {p : ℂ}, p ∈ triSet a b c → p ≠ c → baryC a b c p < 1 := by
    intro p hp hpc
    dsimp only [triSet] at hp
    by_cases h1 : 0 ≤ zcross (b - a) (c - a)
    · rw [ite_eq_left h1] at hp
      have hpos := lt_of_le_of_ne h1 hΔ.symm
      have hb := (mem_closedTri_iff_bary hpos).mp hp
      refine lt_of_le_of_ne (by dsimp only [baryA] at hb; linarith only [hb.1, hb.2.1]) fun heq =>
        hpc (bary_eq_c hΔ (by dsimp only [baryA] at hb ⊢; linarith only [hb.1, hb.2.1, heq])
          (by dsimp only [baryA] at hb ⊢; linarith only [hb.1, hb.2.1, heq]))
    · rw [ite_eq_right h1] at hp
      have hpos : 0 < zcross (c - a) (b - a) := by
        rw [zcross_antisymm]; linarith only [not_le.mp h1]
      have hb := (mem_closedTri_iff_bary hpos).mp hp
      have heq_bc : baryB a c b p = baryC a b c p := by
        dsimp only [baryB, baryC]
        rw [zcross_antisymm (b - a) (p - a), zcross_antisymm (b - a) (c - a)]
        exact neg_div_neg_eq _ _
      refine lt_of_le_of_ne (by dsimp only [baryA] at hb; linarith only [hb.1, hb.2.2, heq_bc])
        fun heq => hpc (bary_eq_b hpos.ne'
          (by dsimp only [baryA] at hb ⊢; linarith only [hb.1, hb.2.2, heq_bc, heq])
          (by dsimp only [baryA] at hb ⊢; linarith only [hb.1, hb.2.2, heq_bc, heq]))
  have hxlt := lt1_of_triSet hx hxc
  have hylt := lt1_of_triSet hy hyc
  have sub_xy : ∀ {x' y' : ℂ}, 0 < zcross (x' - a) (y' - a) →
      baryC a b c x' < 1 → baryC a b c y' < 1 → c ∈ closedTri a x' y' → False := by
    intro x' y' hxypos hx'lt hy'lt hc'
    have hcb := (mem_closedTri_iff_bary hxypos).mp hc'
    have hnum : zcross (b - a) (c - a) = baryB a x' y' c * zcross (b - a) (x' - a) +
        baryC a x' y' c * zcross (b - a) (y' - a) := by
      have hsub : c - a = (baryB a x' y' c : ℂ) * (x' - a) +
          (baryC a x' y' c : ℂ) * (y' - a) := by
        have hsum : baryA a x' y' c = 1 - baryB a x' y' c - baryC a x' y' c := rfl
        have hrep := bary_repr hxypos.ne' c
        conv_lhs => rw [hrep, hsum]
        push_cast; ring
      conv_lhs => rw [hsub]
      simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
      ring
    have hlin : baryC a b c c = baryB a x' y' c * baryC a b c x' +
        baryC a x' y' c * baryC a b c y' := by
      have baryC_eq : ∀ q : ℂ,
          baryC a b c q = zcross (b - a) (q - a) / zcross (b - a) (c - a) := fun _ => rfl
      rw [baryC_eq c]
      conv_lhs => arg 1; rw [hnum]
      rw [baryC_eq x', baryC_eq y']
      ring
    rw [(bary_self hΔ).2.2.2.2] at hlin
    have hsum : baryA a x' y' c + baryB a x' y' c + baryC a x' y' c = 1 := by
      dsimp only [baryA]; ring
    rcases eq_or_lt_of_le hcb.2.1 with hB0 | hBpos
    · rcases eq_or_lt_of_le hcb.2.2 with hC0 | hCpos
      · rw [← hB0, ← hC0, zero_mul, zero_mul, add_zero] at hlin; linarith only [hlin]
      · have h1 := mul_lt_mul_of_pos_left hy'lt hCpos
        rw [mul_one] at h1; rw [← hB0, zero_mul, zero_add] at hlin
        linarith only [h1, hlin, hsum, hcb.1, hB0]
    · have h1 := mul_lt_mul_of_pos_left hx'lt hBpos
      have h2 := mul_le_mul_of_nonneg_left hy'lt.le hcb.2.2
      rw [mul_one] at h1 h2
      linarith only [h1, h2, hlin, hsum, hcb.1]
  intro hc
  dsimp only [triSet] at hc
  by_cases h2 : 0 ≤ zcross (x - a) (y - a)
  · rw [ite_eq_left h2] at hc; exact sub_xy (lt_of_le_of_ne h2 hxy.symm) hxlt hylt hc
  · rw [ite_eq_right h2] at hc
    have h2' : 0 < zcross (y - a) (x - a) := by rw [zcross_antisymm]; linarith only [not_le.mp h2]
    exact sub_xy h2' hylt hxlt hc

private theorem not_z_mem_triSet_of_subseg {a r c z : ℂ} (hrc : zcross (r - a) (c - a) ≠ 0)
    (hr : r ∈ openSegC a z) : z ∉ triSet a r c := by
  rcases hr with ⟨t, ht0, ht1, hr_eq⟩
  have hzc_eq : zcross (c - r) (z - r) = -((1 - t) / t) * zcross (r - a) (c - a) := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hz1 : z - r = (((1 - t) / t : ℝ) : ℂ) * (r - a) := by
      apply mul_left_cancel₀ htC
      rw [hr_eq]; push_cast; field_simp [htC]; ring
    have hc1 : c - r = (c - a) - (r - a) := by ring
    rw [hz1, hc1, zcross_real_mul_right]
    simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
  intro hz
  dsimp only [triSet] at hz
  have hfac : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
  by_cases hpos : 0 ≤ zcross (r - a) (c - a)
  · rw [ite_eq_left hpos] at hz
    have hpos' : 0 < zcross (r - a) (c - a) := lt_of_le_of_ne hpos hrc.symm
    have hle : 0 ≤ zcross (c - r) (z - r) := hz.2.1
    rw [hzc_eq] at hle
    nlinarith only [hfac, hpos', hle]
  · rw [ite_eq_right hpos] at hz
    have hneg' : zcross (r - a) (c - a) < 0 := lt_of_not_ge hpos
    have hle : 0 ≤ zcross (r - c) (z - c) := hz.2.1
    rw [zcross_sub_swap, hzc_eq] at hle
    nlinarith only [hfac, hneg', hle]

private theorem triSet_cross_endpoints {a b c x y q z : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : x ≠ y)
    (hz : z ∈ triSet a b c) (hza : z ≠ a) (hzb : z ≠ b) (hz_not_ab : z ∉ openSegC a b)
    (hqaz : q ∈ openSegC a z) (hqxy : q ∈ openSegC x y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ triSet a b c \ {a, b, c})
    (hy_not : y ∉ triSet a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) :
    x = a ∨ y = a ∨ x = c ∨ y = c := by
  have hseg_bary : ∀ {a' b' c' v : ℂ}, 0 < zcross (b' - a') (c' - a') →
      z ∈ closedTri a' b' c' → q ∈ openSegC v z →
      ((v = a' ∧ 0 < baryC a' b' c' z) ∨ (v = c' ∧ 0 < baryA a' b' c' z)) →
      q ∈ closedTri a' b' c' ∧ 0 < baryA a' b' c' q ∧ 0 < baryC a' b' c' q := by
    rintro a' b' c' v hpos hz' ⟨t, ht0, ht1, hq_eq⟩ hvc
    have hzb := (mem_closedTri_iff_bary hpos).mp hz'
    have hcom := bary_combo (a := a') (b := b') (c := c') (x := v) (y := z) t
    have hs := bary_self hpos.ne'
    have hlin_pos : ∀ {u w : ℝ}, (u = 1 ∧ 0 ≤ w) ∨ (u = 0 ∧ 0 < w) → 0 < (1 - t) * u + t * w := by
      rintro u w (⟨rfl, hw⟩ | ⟨rfl, hw⟩)
      · rw [mul_one]
        exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht1) (mul_nonneg ht0.le hw)
      · rw [mul_zero, zero_add]
        exact mul_pos ht0 hw
    have hqA : 0 < baryA a' b' c' q := by
      rw [hq_eq, hcom.1]
      exact hlin_pos (match hvc with
        | Or.inl ⟨rfl, _⟩ => Or.inl ⟨hs.1.1, hzb.1⟩
        | Or.inr ⟨rfl, hzA⟩ => Or.inr ⟨hs.2.2.1, hzA⟩)
    have hqB : 0 ≤ baryB a' b' c' q := by
      have hvB : baryB a' b' c' v = 0 := match hvc with
        | Or.inl ⟨rfl, _⟩ => hs.1.2.1
        | Or.inr ⟨rfl, _⟩ => hs.2.2.2.1
      rw [hq_eq, hcom.2.1, hvB, mul_zero, zero_add]
      exact mul_nonneg ht0.le hzb.2.1
    have hqC : 0 < baryC a' b' c' q := by
      rw [hq_eq, hcom.2.2]
      exact hlin_pos (match hvc with
        | Or.inl ⟨rfl, hzC⟩ => Or.inr ⟨hs.1.2.2, hzC⟩
        | Or.inr ⟨rfl, _⟩ => Or.inl ⟨hs.2.2.2.2, hzb.2.2⟩)
    exact ⟨(mem_closedTri_iff_bary hpos).mpr ⟨hqA.le, hqB, hqC.le⟩, hqA, hqC⟩
  dsimp only [triSet] at hz hx_not hy_not
  split_ifs at hz hx_not hy_not with hpos
  · have hpos' := lt_of_le_of_ne hpos hΔ.symm
    have hzC_pos := baryC_pos_of_not_edge_ab hpos' hz hza hzb hz_not_ab
    obtain ⟨hq_tri, hqA, hqC⟩ := hseg_bary hpos' hz hqaz (Or.inl ⟨rfl, hzC_pos⟩)
    exact tri_cross_endpoints hpos' hxy hdisjAB hdisjBC ha_not hb_not hc_not
      hx_not hy_not hxb hyb hq_tri hqA hqC hqxy
  · have hpos_cba : 0 < zcross (b - c) (a - c) := by
      rw [zcross_tri_rot, zcross_antisymm]
      linarith only [not_le.mp hpos]
    have htri_eq : closedTri a c b = closedTri c b a := closedTri_rot_eq a c b
    rw [htri_eq] at hz hx_not hy_not
    have hzA_pos := baryA_pos_of_not_edge_bc hpos_cba hz hzb hza (openSegC_symm a b ▸ hz_not_ab)
    obtain ⟨hq_tri, hqA, hqC⟩ := hseg_bary hpos_cba hz hqaz (Or.inr ⟨rfl, hzA_pos⟩)
    have hnot_swap : ∀ {w : ℂ}, w ∉ closedTri c b a \ {a, b, c} →
        w ∉ closedTri c b a \ {c, b, a} := fun hw ⟨h1, h2⟩ => hw ⟨h1, by
      rintro (rfl | rfl | rfl)
      · exact h2 (Or.inr (Or.inr rfl))
      · exact h2 (Or.inr (Or.inl rfl))
      · exact h2 (Or.inl rfl)⟩
    rcases tri_cross_endpoints hpos_cba hxy
        (openSegC_symm c b ▸ hdisjBC) (openSegC_symm b a ▸ hdisjAB)
        hc_not hb_not ha_not (hnot_swap hx_not) (hnot_swap hy_not) hxb hyb hq_tri hqA hqC hqxy
      with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem leftHalf_of_mem_triSet {u v : ℂ} {m r a q : ℂ}
    (hm : m = ((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)
    (hΔ : zcross (r - m) (a - m) ≠ 0)
    (hr : 0 < zcross (v - u) (r - u)) (ha : 0 < zcross (v - u) (a - u))
    (hq : q ∈ triSet m r a) (hqm : q ≠ m) :
    0 < zcross (v - u) (q - u) := by
  have hm0 : zcross (v - u) (m - u) = 0 := by rw [hm]; exact zcross_mid_zero u v
  have sub_pos : ∀ {b' c' : ℂ}, 0 < zcross (b' - m) (c' - m) →
      0 < zcross (v - u) (b' - u) → 0 < zcross (v - u) (c' - u) →
      q ∈ closedTri m b' c' → 0 < zcross (v - u) (q - u) := by
    intro b' c' hpos hb' hc' hqc
    have hb := (mem_closedTri_iff_bary hpos).mp hqc
    have hsplit : q - u = (baryA m b' c' q : ℂ) * (m - u) +
        (baryB m b' c' q : ℂ) * (b' - u) + (baryC m b' c' q : ℂ) * (c' - u) := by
      have hrep := bary_repr hpos.ne' q
      nth_rw 1 [hrep]
      dsimp only [baryA]
      push_cast; ring
    have hz : zcross (v - u) (q - u) = baryB m b' c' q * zcross (v - u) (b' - u) +
        baryC m b' c' q * zcross (v - u) (c' - u) := by
      rw [hsplit]
      simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] at hm0 ⊢
      linear_combination baryA m b' c' q * hm0
    rw [hz]
    rcases eq_or_lt_of_le hb.2.1 with hB0 | hBpos
    · rcases eq_or_lt_of_le hb.2.2 with hC0 | hCpos
      · exact False.elim (hqm (bary_eq_a hpos.ne' hB0.symm hC0.symm))
      · rw [← hB0, zero_mul, zero_add]; exact mul_pos hCpos hc'
    · exact add_pos_of_pos_of_nonneg (mul_pos hBpos hb') (mul_nonneg hb.2.2 hc'.le)
  dsimp only [triSet] at hq
  split_ifs at hq with hpos
  · exact sub_pos (lt_of_le_of_ne hpos hΔ.symm) hr ha hq
  · have hpos' : 0 < zcross (a - m) (r - m) := by
      rw [zcross_antisymm]; linarith only [not_le.mp hpos]
    exact sub_pos hpos' ha hr hq

private theorem zcross_seg_collinear {m a b q : ℂ}
    (hqma : q ∈ openSegC m a) (hqab : q ∈ openSegC a b) :
    zcross (a - m) (b - m) = 0 := by
  rcases hqma with ⟨t, _, _, hteq⟩
  rcases hqab with ⟨s, hs0, _, hseq⟩
  have hdiff : ((1 - t : ℝ) : ℂ) * (m - a) = (s : ℂ) * (b - a) := by
    have h1 : q - a = ((1 - t : ℝ) : ℂ) * (m - a) := by rw [hteq]; push_cast; ring
    have h2 : q - a = (s : ℂ) * (b - a) := by rw [hseq]; push_cast; ring
    exact h1.symm.trans h2
  have hz0 : s * zcross (a - m) (b - a) = 0 := by
    have hcon := congrArg (zcross (a - m)) hdiff
    rw [zcross_real_mul_right, zcross_real_mul_right, show m - a = -(a - m) by ring] at hcon
    have hneg : zcross (a - m) (-(a - m)) = 0 := by
      simp only [zcross, Complex.neg_re, Complex.neg_im]; ring
    rw [hneg, mul_zero] at hcon
    exact hcon.symm
  have hba : zcross (a - m) (b - a) = 0 := (mul_eq_zero.mp hz0).resolve_left hs0.ne'
  have : zcross (a - m) (b - m) = zcross (a - m) (b - a) + zcross (a - m) (a - m) := by
    simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
  rw [this, hba, zcross_self, add_zero]

private theorem openSegC_disjoint_of_adj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {c₁ d₁ c₂ d₂ : V} (h1 : H.Adj c₁ d₁) (h2 : H.Adj c₂ d₂) (hne : s(c₁, d₁) ≠ s(c₂, d₂)) :
    Disjoint (openSegC (zpos D.pos c₁) (zpos D.pos d₁))
      (openSegC (zpos D.pos c₂) (zpos D.pos d₂)) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hq1, hq2⟩
  rw [mem_openSegC_iff_openSegment] at hq1 hq2
  exact Set.disjoint_left.mp (hdisj c₁ d₁ c₂ d₂ h1 h2 hne) hq1 hq2

private theorem openSegC_disjoint_mid_side {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v a' c d : V} (huv : H.Adj u v) (ha' : a' = u ∨ a' = v)
    (hcd : H.Adj c d) (hsne : s(c, d) ≠ s(u, v)) :
    Disjoint (openSegC (zpos D.pos c) (zpos D.pos d))
      (openSegC (zpos D.pos a')
        (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)) := by
  have hm_seg := midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)
  rcases ha' with ha'u | ha'v
  · rw [ha'u]
    exact (openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right (openSegC_left_sub hm_seg)
  · rw [ha'v, openSegC_symm (zpos D.pos v)]
    exact (openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right
      (openSegC_left_sub_right hm_seg)

private theorem notMem_openSegC_of_mid_ray {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v c d : V} {m b : ℂ} (huv : H.Adj u v)
    (hm_seg : m ∈ openSegC (zpos D.pos u) (zpos D.pos v))
    (hm0 : zcross (zpos D.pos v - zpos D.pos u) (m - zpos D.pos u) = 0)
    (hb : 0 < zcross (zpos D.pos v - zpos D.pos u) (b - zpos D.pos u))
    (hcd : H.Adj c d) (hnd : ¬ Disjoint (openSegC m b) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    m ∉ openSegC (zpos D.pos c) (zpos D.pos d) := by
  let p := zpos D.pos
  intro hmcd
  have hsne : s(c, d) ≠ s(u, v) := by
    intro heq
    rcases Set.not_disjoint_iff.mp hnd with ⟨q, hqmb, hqcd⟩
    have hquv : q ∈ openSegC (p u) (p v) := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqcd
      · rwa [openSegC_symm]
    have hz0 : zcross (p v - p u) (q - p u) = 0 := zcross_of_mem_openSegC hquv
    rcases hqmb with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo, hm0, mul_zero, zero_add] at hz0
    exact (mul_pos ht0 hb).ne' hz0
  exact Set.disjoint_left.mp (openSegC_disjoint_of_adj D hdisj hcd huv hsne) hmcd hm_seg

private theorem zcross_sub_edge_endpoint_ne_zero {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {m q r : ℂ} {a c d : V} (hcd : H.Adj c d)
    (ha : a = c ∨ a = d) (hmq : m ≠ q) (hrmq : r ∈ openSegC m q)
    (hrcd : r ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_not_v : ∀ x : V, m ≠ zpos D.pos x)
    (hno_v : ∀ x : V, zpos D.pos x ∉ openSegC m q)
    (hm_not_edge : m ∉ openSegC (zpos D.pos c) (zpos D.pos d))
    (hq_not_edge : q ∉ openSegC (zpos D.pos c) (zpos D.pos d)) :
    zcross (r - m) (zpos D.pos a - m) ≠ 0 := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  intro hz0
  have hfa : zcross (q - m) (p a - m) = 0 := by
    rcases hrmq with ⟨t, ht0, _, hreq⟩
    have hsub : r - m = (t : ℂ) * (q - m) := by rw [hreq]; push_cast; ring
    rw [hsub, zcross_real_mul_left] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left ht0.ne'
  have hother : ∀ {a' b' : V}, r ∈ openSegC (p a') (p b') →
      zcross (q - m) (p a' - m) = 0 → zcross (q - m) (p b' - m) = 0 := by
    intro a' b' hrab hza
    rcases hrab with ⟨s, hs0, _, hrs⟩
    have hz_r : zcross (q - m) (r - m) = 0 := zcross_of_mem_openSegC hrmq
    have hdiff : r - m = ((1 - s : ℝ) : ℂ) * (p a' - m) + (s : ℂ) * (p b' - m) := by
      rw [hrs]; push_cast; ring
    rw [hdiff, zcross_combo, hza, mul_zero, zero_add] at hz_r
    exact (mul_eq_zero.mp hz_r).resolve_left hs0.ne'
  have hcol : zcross (q - m) (p c - m) = 0 ∧ zcross (q - m) (p d - m) = 0 := by
    rcases ha with rfl | rfl
    · exact ⟨hfa, hother hrcd hfa⟩
    · exact ⟨hother (by rw [openSegC_symm]; exact hrcd) hfa, hfa⟩
  have hne_pair : ¬ ((m = p c ∧ q = p d) ∨ (m = p d ∧ q = p c)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact hm_not_v c h; exact hm_not_v d h]
  rcases mem_openSegC_or_of_collinear_inter hmq (fun h => hcd.ne (hp_inj h))
      hne_pair hcol ⟨r, hrmq, hrcd⟩ with h | h | h | h
  · exact hno_v c h
  · exact hno_v d h
  · exact hm_not_edge h
  · exact hq_not_edge h

private theorem triSet_swap_bc {a b c : ℂ} (h : zcross (b - a) (c - a) ≠ 0) :
    triSet a c b = triSet a b c := by
  dsimp only [triSet]
  have hneg : zcross (c - a) (b - a) = -zcross (b - a) (c - a) := zcross_antisymm _ _
  by_cases h1 : 0 ≤ zcross (b - a) (c - a)
  · have h2 : ¬ 0 ≤ zcross (c - a) (b - a) := by
      have := lt_of_le_of_ne h1 h.symm
      linarith only [hneg, this]
    rw [ite_eq_right h2, ite_eq_left h1]
  · have h2 : 0 ≤ zcross (c - a) (b - a) := by linarith only [hneg, not_le.mp h1]
    rw [ite_eq_left h2, ite_eq_right h1]

private theorem openSegC_disjoint_edge_of_mem_triSet {m r a xa ya w : ℂ}
    (hra : a = xa ∨ a = ya) (hr_seg : r ∈ openSegC xa ya)
    (hnoncol : zcross (r - m) (a - m) ≠ 0) (hw : w ∈ triSet m r a) :
    Disjoint (openSegC m w) (openSegC xa ya) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro q ⟨⟨t, ht0, ht1, hq_eq⟩, hqe⟩
  have hc0 : zcross (a - r) (q - r) = 0 := by
    rcases hra with rfl | rfl <;> rcases hr_seg with ⟨tr, _, _, hr_eq⟩ <;>
      rcases hqe with ⟨tq, _, _, hq_eq'⟩ <;> rw [hq_eq', hr_eq] <;>
      simp only [zcross, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hzm : zcross (a - r) (m - r) = zcross (r - m) (a - m) := zcross_tri_rot m r a
  have hzq : zcross (a - r) (q - r) =
      (1 - t) * zcross (a - r) (m - r) + t * zcross (a - r) (w - r) :=
    hq_eq ▸ zcross_sub_combo r (a - r) m w t
  dsimp only [triSet] at hw
  split_ifs at hw with hpos
  · have hpos' : 0 < zcross (a - r) (m - r) := hzm ▸ lt_of_le_of_ne hpos hnoncol.symm
    nlinarith only [hc0, hzq, ht0, ht1, hpos', hw.2.1]
  · have hneg' : zcross (a - r) (m - r) < 0 := hzm ▸ lt_of_not_ge hpos
    have hw0 : zcross (a - r) (w - r) ≤ 0 := by
      have := hw.2.1
      rw [zcross_sub_swap r a w] at this
      linarith only [this]
    nlinarith only [hc0, hzq, ht0, ht1, hneg', hw0]

private theorem mem_openSegC_of_zcross_zero_mem_triSet {m r a q : ℂ}
    (hnoncol : zcross (r - m) (a - m) ≠ 0) (hq : q ∈ triSet m r a)
    (hqm : q ≠ m) (hqa : q ≠ a) (hcol : zcross (a - m) (q - m) = 0) :
    q ∈ openSegC m a := by
  dsimp only [triSet] at hq
  split_ifs at hq with hpos
  · have hpos' := lt_of_le_of_ne hpos hnoncol.symm
    have hqb := (mem_closedTri_iff_bary hpos').mp hq
    have hB0 : baryB m r a q = 0 := by
      dsimp only [baryB]
      rw [zcross_antisymm, hcol, neg_zero, zero_div]
    exact mem_openSegC_ac_of_bary_pos hpos' hB0
      (lt_of_le_of_ne hqb.1 fun hA0 => hqa (bary_eq_c hpos'.ne' hA0.symm hB0))
      (lt_of_le_of_ne hqb.2.2 fun hC0 => hqm (bary_eq_a hpos'.ne' hB0 hC0.symm))
  · have hpos' : 0 < zcross (a - m) (r - m) := by
      rw [zcross_antisymm]
      linarith only [not_le.mp hpos]
    have hqb := (mem_closedTri_iff_bary hpos').mp hq
    have hC0 : baryC m a r q = 0 := by
      dsimp only [baryC]
      rw [hcol, zero_div]
    exact mem_openSegC_ab_of_bary_pos hpos' hC0
      (lt_of_le_of_ne hqb.1 fun hA0 => hqa (bary_eq_b hpos'.ne' hA0.symm hC0))
      (lt_of_le_of_ne hqb.2.1 fun hB0 => hqm (bary_eq_a hpos'.ne' hB0.symm hC0))

private theorem exists_endpoint_on_side_ma {m a c d q : ℂ}
    (hma : m ≠ a) (hcd : c ≠ d) (ha_end : a = c ∨ a = d)
    (hm_ne_c : m ≠ c) (hm_ne_d : m ≠ d)
    (hm_nc : m ∉ openSegC c d) (ha_nc : a ∉ openSegC c d)
    (hqma : q ∈ openSegC m a) (hqcd : q ∈ openSegC c d) :
    c ∈ openSegC m a ∨ d ∈ openSegC m a := by
  have hcol : zcross (a - m) (c - m) = 0 ∧ zcross (a - m) (d - m) = 0 := by
    rcases ha_end with rfl | rfl
    · exact ⟨zcross_self _, zcross_seg_collinear hqma hqcd⟩
    · exact ⟨zcross_seg_collinear hqma (openSegC_symm c a ▸ hqcd), zcross_self _⟩
  have hne_pair : ¬ ((m = c ∧ a = d) ∨ (m = d ∧ a = c)) := by
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hm_ne_c h
    · exact hm_ne_d h
  rcases mem_openSegC_or_of_collinear_inter hma hcd hne_pair hcol ⟨q, hqma, hqcd⟩
      with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hm_nc h).elim
  · exact (ha_nc h).elim

private theorem openSegC_sub_of_endpoint {r a x y : ℂ} (ha : a = x ∨ a = y)
    (hr : r ∈ openSegC x y) : openSegC r a ⊆ openSegC x y := by
  rcases ha with rfl | rfl
  · rw [openSegC_symm]
    exact openSegC_left_sub hr
  · exact openSegC_left_sub_right hr

private theorem triSet_crossing_edge_hits_a {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v a xa ya w c d : V} {r q : ℂ} (huv : H.Adj u v) (hxa : H.Adj xa ya)
    (hra : a = xa ∨ a = ya) (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (hnoncol : zcross (r - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v))
      (zpos D.pos a - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)) ≠ 0)
    (hmr : ∀ x y : V, H.Adj x y →
      Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r)
        (openSegC (zpos D.pos x) (zpos D.pos y)))
    (hwT : zpos D.pos w ∈ triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
      ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r (zpos D.pos a))
    (hcd : H.Adj c d)
    (hqmw : q ∈ openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)
      (zpos D.pos w))
    (hqcd : q ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_nc : (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) ∉
      openSegC (zpos D.pos c) (zpos D.pos d))
    (hnot_sdiff_c : zpos D.pos c ∉ triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
      ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r (zpos D.pos a) \
      {((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v, r, zpos D.pos a})
    (hnot_sdiff_d : zpos D.pos d ∉ triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
      ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r (zpos D.pos a) \
      {((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v, r, zpos D.pos a}) :
    a = c ∨ a = d := by
  let p := zpos D.pos
  let m : ℂ := ((1 / 2 : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hr_not_v : ∀ z : V, r ≠ p z := not_eq_zpos_of_mem_openSegC D hxa hr_seg
  have hsne : s(c, d) ≠ s(xa, ya) := fun h =>
    Set.disjoint_left.mp (openSegC_disjoint_edge_of_mem_triSet
      (hra.imp (congrArg p) (congrArg p)) hr_seg hnoncol hwT) hqmw <|
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqcd)
        (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hqcd)
  have hdx := openSegC_disjoint_of_adj D hdisj hcd hxa hsne
  have hres := triSet_cross_endpoints hnoncol (fun h => hcd.ne (hp_inj h)) hwT
    (hm_not_v w).symm (hr_not_v w).symm
    (fun h => Set.disjoint_left.mp (hmr c d hcd) (openSegC_left_sub h hqmw) hqcd)
    hqmw hqcd (hmr c d hcd).symm
    (hdx.mono_right (openSegC_sub_of_endpoint (hra.imp (congrArg p) (congrArg p)) hr_seg))
    hm_nc (fun h => Set.disjoint_left.mp hdx h hr_seg) (zpos_notMem_openSegC_of_adj D hcd a)
    hnot_sdiff_c hnot_sdiff_d (hr_not_v c).symm (hr_not_v d).symm
  exact hres.elim (fun h => (hm_not_v c h.symm).elim)
    (fun h => h.elim (fun h => (hm_not_v d h.symm).elim)
      (fun h => h.imp (fun h' => hp_inj h'.symm) (fun h' => hp_inj h'.symm)))

private theorem unblocked_ray_of_empty_tri {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v a xa ya : V} {r : ℂ} (huv : H.Adj u v) (hxa : H.Adj xa ya) (hra : a = xa ∨ a = ya)
    (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (ha_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u))
    (hnoncol : zcross (r - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v))
      (zpos D.pos a - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)) ≠ 0)
    (hmr : ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r)
        (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hempty : ∀ w : V, w ≠ a → zpos D.pos w ∉
      triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r
        (zpos D.pos a)) :
    (∀ z : V, zpos D.pos z ∉ openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
      ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos a)) ∧
    ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos a))
        (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  classical
  let p := zpos D.pos
  let m : ℂ := ((1 / 2 : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v
  let T := triSet m r (p a)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hnot_ma : ∀ z : V, p z ∉ openSegC m (p a) := by
    rintro z ⟨t, ht0, ht1, hzeq⟩
    have hza : z ≠ a := fun h => right_notMem_openSegC (hm_not_v a) ⟨t, ht0, ht1, h ▸ hzeq⟩
    have hzt : p z ∈ T := by
      rw [hzeq]
      exact triSet_convex mem_triSet_self.1 mem_triSet_self.2.2 ht0.le ht1.le
    exact hempty z hza hzt
  refine ⟨hnot_ma, fun c d hcd => by_contra fun hnd => ?_⟩
  have hm_nc : m ∉ openSegC (p c) (p d) :=
    notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v))
      (zcross_mid_zero (p u) (p v)) ha_lh hcd hnd
  have hnot_sdiff (v₀ : V) : p v₀ ∉ T \ {m, r, p a} := fun ⟨h1, h2⟩ =>
    if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva))) else hempty v₀ hva h1
  rcases Set.not_disjoint_iff.mp hnd with ⟨q, hqma, hqcd⟩
  have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr
    mem_triSet_self.2.2 hcd hqma hqcd hm_nc (hnot_sdiff c) (hnot_sdiff d)
  exact (exists_endpoint_on_side_ma (hm_not_v a) (fun h => hcd.ne (zpos_inj D.inj h))
    (ha_end.imp (congrArg p) (congrArg p)) (hm_not_v c) (hm_not_v d) hm_nc
    (zpos_notMem_openSegC_of_adj D hcd a) hqma hqcd).elim (hnot_ma c) (hnot_ma d)

private theorem first_edge_crossing_leftHalf {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v z : V} {m : ℂ} (huv : H.Adj u v)
    (hm : m = ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)
    (hz_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hno_v : ∀ w : V, zpos D.pos w ∉ openSegC m (zpos D.pos z))
    (hex : ∃ c d : V, H.Adj c d ∧
      ¬ Disjoint (openSegC m (zpos D.pos z)) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    ∃ x₂ y₂ : V, ∃ r₂ : ℂ, H.Adj x₂ y₂ ∧ r₂ ∈ openSegC m (zpos D.pos z) ∧
      r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u) ∧
      m ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m r₂) (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  let p := zpos D.pos
  have hm_not_v : ∀ w : V, m ≠ p w := fun w => hm ▸ midC_ne_zpos D huv w
  have hm0 : zcross (p v - p u) (m - p u) = 0 := hm ▸ zcross_mid_zero (p u) (p v)
  have hm_ne_edge (c d : V) (hcd : H.Adj c d)
      (hnd : ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))) :=
    notMem_openSegC_of_mid_ray D hdisj huv (hm ▸ midC_mem_openSegC (p u) (p v)) hm0 hz_lh hcd hnd
  rcases first_edge_crossing D m (p z) (hm_not_v z) hno_v hm_not_v hm_ne_edge
      (fun _ _ hcd => zpos_notMem_openSegC_of_adj D hcd z) hex with
    ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hmr₂⟩
  have hr₂_lh : 0 < zcross (p v - p u) (r₂ - p u) := by
    rcases hr₂mz with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo, hm0, mul_zero, zero_add]
    exact mul_pos ht0 hz_lh
  exact ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh,
    hm_ne_edge x₂ y₂ hx₂y₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂xy⟩), hmr₂⟩

open Classical in
private theorem exists_unblocked_ray_in_tri {V : Type*} [Fintype V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v : V} (huv : H.Adj u v)
    (k : ℕ) : ∀ (r : ℂ) (a xa ya : V),
    H.Adj xa ya → (a = xa ∨ a = ya) →
    r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (r - zpos D.pos u) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u) →
    zcross (r - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v))
      (zpos D.pos a - (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)) ≠ 0 →
    (∀ c d : V, H.Adj c d →
      Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r)
        (openSegC (zpos D.pos c) (zpos D.pos d))) →
    (Finset.univ.filter fun w : V => zpos D.pos w ∈
      triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r
        (zpos D.pos a)).card ≤ k →
    ∃ w : V,
      zpos D.pos w ∈ triSet (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) r (zpos D.pos a) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
          ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r a xa ya hxa hra hr_seg hr_lh ha_lh hnoncol hmr hk
    let p := zpos D.pos
    let m : ℂ := ((1 / 2 : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v
    let T := triSet m r (p a)
    let S := Finset.univ.filter fun w : V => w ≠ a ∧ p w ∈ T
    have hp_inj := zpos_inj D.inj
    have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
    by_cases hS : S.Nonempty
    · rcases ray_closest_vertex p m S (fun w _ h => hm_not_v w h.symm) hS.choose_spec with
        ⟨z, hzS, _, _, hz_closest⟩
      obtain ⟨hza, hzT⟩ := (Finset.mem_filter.mp hzS).2
      have hz_lh := leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hzT (hm_not_v z).symm
      have hno_v_z : ∀ w : V, p w ∉ openSegC m (p z) := fun w hw => by
        by_cases hwa : w = a
        · have h1 : zcross (p a - m) (r - m) ≠ 0 := by
            rw [zcross_antisymm]
            exact neg_ne_zero.mpr hnoncol
          exact (triSet_swap_bc hnoncol ▸ not_z_mem_triSet_of_subseg h1 (hwa ▸ hw)) hzT
        · rcases hw with ⟨tw, htw0, htw1, hw_eq⟩
          exact hz_closest w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa,
            hw_eq ▸ triSet_convex mem_triSet_self.1 hzT htw0.le htw1.le⟩) ⟨tw, htw0, htw1, hw_eq⟩
      by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
      · rcases first_edge_crossing_leftHalf D hdisj huv rfl hz_lh hno_v_z hex with
          ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
        have hr₂_tri : r₂ ∈ T :=
          let ⟨_, ht0, ht1, h⟩ := hr₂mz
          h ▸ triSet_convex mem_triSet_self.1 hzT ht0.le ht1.le
        have hcard_lt {T₂ : Set ℂ} {v₀ : V} (hsub : T₂ ⊆ T) (hvT : p v₀ ∈ T) (hvnot : p v₀ ∉ T₂) :
            (Finset.univ.filter fun w : V => p w ∈ T₂).card < k :=
          (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hw).2⟩).mpr
            ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩,
              fun h => hvnot (Finset.mem_filter.mp h).2⟩)).trans_le hk
        by_cases h_in_S : x₂ ∈ S ∨ y₂ ∈ S
        · rcases exists_oriented_edge_of_or (p := p) h_in_S hx₂y₂ hr₂xy with
            ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
          obtain ⟨hc₂a, hc₂T⟩ := (Finset.mem_filter.mp hc₂S).2
          have hm_nc2 : m ∉ openSegC (p c₂) (p d₂) :=
            notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v))
              (zcross_mid_zero (p u) (p v)) hz_lh hc₂d₂
              (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩)
          have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z) hr₂mz
            hr₂c₂d₂ hm_not_v hno_v_z hm_nc2 (zpos_notMem_openSegC_of_adj D hc₂d₂ z)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ mem_triSet_self.1 hr₂_tri hc₂T
          have ha_not := not_c_mem_triSet_of_sub hnoncol hnc₂ hr₂_tri hc₂T
            (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy a) (fun h => hc₂a (hp_inj h))
          rcases ih _ (hcard_lt hT₂_sub mem_triSet_self.2.2 ha_not) r₂ c₂ c₂ d₂ hc₂d₂ (Or.inl rfl)
              hr₂c₂d₂ hr₂_lh
              (leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hc₂T (hm_not_v c₂).symm)
              hnc₂ hmr₂ le_rfl with ⟨w, hwT₂, hwlh, hwnov, hwdisj⟩
          exact ⟨w, hT₂_sub hwT₂, hwlh, hwnov, hwdisj⟩
        · push Not at h_in_S
          have hnot_sdiff {v₀ : V} (hv₀ : v₀ ∉ S) : p v₀ ∉ T \ {m, r, p a} := fun ⟨h1, h2⟩ =>
            if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva)))
            else hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, h1⟩)
          have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr hzT
            hx₂y₂ hr₂mz hr₂xy hm_nc (hnot_sdiff h_in_S.1) (hnot_sdiff h_in_S.2)
          have hnc₂ : zcross (r₂ - m) (p a - m) ≠ 0 := fun hz0 => by
            rcases hr₂mz with ⟨t, ht0, ht1, hr2_eq⟩
            have hsub : r₂ - m = (t : ℂ) * (p z - m) := by
              rw [hr2_eq]
              dsimp only [m, p]
              push_cast
              ring
            have hcol : zcross (p a - m) (p z - m) = 0 := by
              rw [hsub, zcross_real_mul_left] at hz0
              rw [zcross_antisymm, (mul_eq_zero.mp hz0).resolve_left ht0.ne', neg_zero]
            have hz_ma := mem_openSegC_of_zcross_zero_mem_triSet hnoncol hzT (hm_not_v z).symm
              (fun h => hza (hp_inj h)) hcol
            have hnot_ma {v₀ : V} (hv₀ : v₀ ∉ S) : p v₀ ∉ openSegC m (p a) :=
              fun ⟨tv, htv0, htv1, hveq⟩ => hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun hv => right_notMem_openSegC (hm_not_v a) ⟨tv, htv0, htv1, hv ▸ hveq⟩,
                hveq ▸ triSet_convex mem_triSet_self.1 mem_triSet_self.2.2 htv0.le htv1.le⟩)
            exact (exists_endpoint_on_side_ma (hm_not_v a) (fun h => hx₂y₂.ne (hp_inj h))
              (ha_end.imp (congrArg p) (congrArg p)) (hm_not_v x₂) (hm_not_v y₂) hm_nc
              (zpos_notMem_openSegC_of_adj D hx₂y₂ a)
              (openSegC_left_sub hz_ma ⟨t, ht0, ht1, hr2_eq⟩) hr₂xy).elim
              (hnot_ma h_in_S.1) (hnot_ma h_in_S.2)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ mem_triSet_self.1 hr₂_tri
            mem_triSet_self.2.2
          rcases ih _ (hcard_lt hT₂_sub hzT (not_z_mem_triSet_of_subseg hnc₂ hr₂mz)) r₂ a x₂ y₂
              hx₂y₂ ha_end hr₂xy hr₂_lh ha_lh hnc₂ hmr₂ le_rfl with ⟨w, hwT₂, hwlh, hwnov, hwdisj⟩
          exact ⟨w, hT₂_sub hwT₂, hwlh, hwnov, hwdisj⟩
      · push Not at hex
        exact ⟨z, hzT, hz_lh, hno_v_z, hex⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      obtain ⟨hnov, hdisj_a⟩ := unblocked_ray_of_empty_tri D hdisj huv hxa hra hr_seg ha_lh hnoncol
        hmr fun w hwa hwT => Finset.notMem_empty w
          (hS ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwT⟩)
      exact ⟨a, mem_triSet_self.2.2, ha_lh, hnov, hdisj_a⟩

private theorem exists_unblocked_ray_from_mid {V : Type*} [Finite V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
        ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (((1 / 2 : ℝ) : ℂ) * zpos D.pos u +
          ((1 / 2 : ℝ) : ℂ) * zpos D.pos v) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := ((1 / 2 : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v
  let L := Finset.univ.filter fun w : V => 0 < zcross (p v - p u) (p w - p u)
  have hp_inj := zpos_inj D.inj
  have hm_seg : m ∈ openSegC (p u) (p v) := midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hm_not_L : ∀ z ∈ L, p z ≠ m := fun z _ h => hm_not_v z h.symm
  have hw₀L : w₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩
  rcases ray_closest_vertex p m L hm_not_L hw₀L with ⟨z, hzL, _, _, hz_close⟩
  have hz_lh : 0 < zcross (p v - p u) (p z - p u) := (Finset.mem_filter.mp hzL).2
  have hm0 : zcross (p v - p u) (m - p u) = 0 := zcross_mid_zero (p u) (p v)
  have hno_v_z : ∀ x : V, p x ∉ openSegC m (p z) := by
    intro x ⟨t, ht0, ht1, hx_eq⟩
    have hx_lh : 0 < zcross (p v - p u) (p x - p u) := by
      rw [hx_eq, zcross_sub_combo, hm0, mul_zero, zero_add]; exact mul_pos ht0 hz_lh
    exact hz_close x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lh⟩) ⟨t, ht0, ht1, hx_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
  · have hm_no : ∀ c d : V, H.Adj c d →
        ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d)) →
        m ∉ openSegC (p c) (p d) := fun c d hcd hnd =>
      notMem_openSegC_of_mid_ray D hdisj huv hm_seg hm0 hz_lh hcd hnd
    have hb_no : ∀ c d : V, H.Adj c d → p z ∉ openSegC (p c) (p d) := fun c d hcd h =>
      D.no_vertex_on_edge c d z hcd ((zpos_mem_openSegC_iff D.pos c d z).mp h)
    rcases first_edge_crossing D m (p z) (hm_not_v z) hno_v_z hm_not_v hm_no hb_no hex with
      ⟨x₁, y₁, r₁, hx₁y₁, hr₁mz, hr₁xy, hmr₁⟩
    have hr₁_lh : 0 < zcross (p v - p u) (r₁ - p u) := by
      rcases hr₁mz with ⟨t, ht0, _, rfl⟩
      rw [zcross_sub_combo, hm0, mul_zero, zero_add]; exact mul_pos ht0 hz_lh
    have hx₁_lh_or : 0 < zcross (p v - p u) (p x₁ - p u) ∨
        0 < zcross (p v - p u) (p y₁ - p u) := by
      rcases hr₁xy with ⟨s, hs0, hs1, hrs⟩
      have hsc := zcross_sub_combo (p u) (p v - p u) (p x₁) (p y₁) s
      rw [← hrs] at hsc
      by_contra hnot
      push Not at hnot
      nlinarith only [hr₁_lh, hsc, hs0, hs1, hnot.1, hnot.2]
    rcases exists_oriented_edge_of_or (p := p) (P := fun a => 0 < zcross (p v - p u) (p a - p u))
        hx₁_lh_or hx₁y₁ hr₁xy with ⟨a, ya, ha_lh, hxa, hr₁xa⟩
    have hnoncol : zcross (r₁ - m) (p a - m) ≠ 0 :=
      zcross_sub_edge_endpoint_ne_zero D hxa (Or.inl rfl) (hm_not_v z) hr₁mz hr₁xa hm_not_v
        hno_v_z (hm_no a ya hxa (Set.not_disjoint_iff.mpr ⟨r₁, hr₁mz, hr₁xa⟩)) (hb_no a ya hxa)
    rcases exists_unblocked_ray_in_tri D hdisj huv _ r₁ a a ya hxa (Or.inl rfl) hr₁xa hr₁_lh
        ha_lh hnoncol hmr₁ le_rfl with ⟨w, _, hwlh, hwnov, hwdisj⟩
    exact ⟨w, hwlh, hwnov, hwdisj⟩
  · push Not at hex
    exact ⟨z, hz_lh, hno_v_z, hex⟩

private theorem triSet_split_mid {u v w m q : ℂ}
    (hm : m = ((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)
    (hq : q ∈ triSet u v w) :
    q ∈ triSet u m w ∨ q ∈ triSet m v w := by
  subst hm
  have h1 := zcross_mid_left u v q
  have h2 := zcross_mid_right u v q
  have hpos_m := zcross_mid_left u v w
  have hpos_mv := zcross_mid_right u v w
  have hmw := zcross_sub_swap (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) w q
  dsimp only [triSet] at hq ⊢
  by_cases h0 : 0 ≤ zcross (v - u) (w - u)
  · have h0m : 0 ≤ zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) (w - u) := by
      linarith only [h0, hpos_m]
    have h0v : 0 ≤ zcross (v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
        (w - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) := by
      linarith only [h0, hpos_mv]
    rw [ite_eq_left h0] at hq
    rw [ite_eq_left h0m, ite_eq_left h0v]
    simp only [closedTri, Set.mem_ofPred_eq] at hq ⊢
    rcases le_total 0 (zcross (w - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
        (q - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))) with hwmq | hwmq
    · left; exact ⟨by linarith only [h1, hq.1], hwmq, hq.2.2⟩
    · right; exact ⟨by linarith only [h2, hq.1], hq.2.1, by linarith only [hmw, hwmq]⟩
  · have h0m : ¬ 0 ≤ zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) (w - u) := by
      linarith only [h0, hpos_m]
    have h0v : ¬ 0 ≤ zcross (v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
        (w - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) := by
      linarith only [h0, hpos_mv]
    rw [ite_eq_right h0] at hq
    rw [ite_eq_right h0m, ite_eq_right h0v]
    simp only [closedTri, Set.mem_ofPred_eq] at hq ⊢
    have hsum := zcross_sub_swap u v q
    have hum : zcross (u - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
        (q - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) =
        (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h1, hsum]; ring
    have hmv : zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - v) (q - v) =
        (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h2, hsum]; ring
    rcases le_total 0 (zcross (w - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
        (q - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))) with hwmq | hwmq
    · right; exact ⟨hwmq, hq.2.1, by linarith only [hmv, hq.2.2]⟩
    · left; exact ⟨hq.1, by linarith only [hmw, hwmq], by linarith only [hum, hq.2.2]⟩

private theorem tri_baryB_pos_no_exit {a b c x y q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (hb_not : b ∉ openSegC x y) (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqC : 0 < baryC a b c q)
    (_hquv : q ∈ openSegC x y) (hsub : openSegC q y ⊆ openSegC x y)
    (hy_not : y ∉ closedTri a b c \ {a, b, c}) (hyb : y ≠ b) (hyB : 0 < baryB a b c y) :
    False := by
  have hy0 : y ∉ closedTri a b c := fun hy => by
    refine hy_not ⟨hy, ?_⟩
    rintro (rfl | rfl | rfl)
    · linarith only [hyB, (bary_self hΔ.ne').1.2.1]
    · exact hyb rfl
    · linarith only [hyB, (bary_self hΔ.ne').2.2.2.1]
  have hqb := (mem_closedTri_iff_bary hΔ).mp hq_tri
  obtain ⟨p, hpseg, hpcases⟩ := triExitRay hΔ hq_tri hy0
    (fun h => by linarith only [h, hqA]) (fun _ => hyB.le) (fun h => by linarith only [h, hqC])
  have hpxy : p ∈ openSegC x y := hsub hpseg
  have hpB : 0 < baryB a b c p := by
    rcases hpseg with ⟨t, ht0, ht1, rfl⟩
    rw [(bary_combo (a := a) (b := b) (c := c) (x := q) (y := y) t).2.1]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) hqb.2.1) (mul_pos ht0 hyB)
  have hB0_of_ac : ∀ z ∈ openSegC a c, baryB a b c z = 0 := fun z ⟨t, _, _, hz⟩ => by
    have hs := bary_self hΔ.ne'
    rw [hz, (bary_combo (a := a) (b := b) (c := c) (x := a) (y := c) t).2.1,
      hs.1.2.1, hs.2.2.2.1]
    ring
  rcases hpcases with hp | hp | hp | rfl | rfl | rfl
  · exact Set.disjoint_left.mp hdisjAB hpxy hp
  · exact Set.disjoint_left.mp hdisjBC hpxy hp
  · linarith only [hpB, hB0_of_ac p hp]
  · linarith only [hpB, (bary_self hΔ.ne').1.2.1]
  · exact hb_not hpxy
  · linarith only [hpB, (bary_self hΔ.ne').2.2.2.1]

private theorem tri_strict_inter_vertex_mem {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hxb : x ≠ b) (hyb : y ≠ b) (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqB : 0 < baryB a b c q) (hqC : 0 < baryC a b c q)
    (hqxy : q ∈ openSegC x y) :
    x ∈ closedTri a b c \ {a, b, c} ∨ y ∈ closedTri a b c \ {a, b, c} := by
  by_contra hnot
  simp only [not_or] at hnot
  have hres := tri_cross_endpoints hΔ hxy hdisjAB hdisjBC ha_not hb_not hc_not
    hnot.1 hnot.2 hxb hyb hq_tri hqA hqC hqxy
  have exit_ac : ∀ {u v : ℂ}, u = a ∨ u = c → q ∈ openSegC u v →
      Disjoint (openSegC u v) (openSegC a b) → Disjoint (openSegC u v) (openSegC b c) →
      b ∉ openSegC u v → v ∉ closedTri a b c \ {a, b, c} → v ≠ b → False := by
    intro u v hu hquv hAB hBC hbn hvnot hvb
    have huB0 : baryB a b c u = 0 :=
      hu.elim (fun h => h ▸ (bary_self hΔ.ne').1.2.1)
        (fun h => h ▸ (bary_self hΔ.ne').2.2.2.1)
    have hvB : 0 < baryB a b c v := by
      rcases hquv with ⟨s, hs0, _, hqe⟩
      have hc := (bary_combo (a := a) (b := b) (c := c) (x := u) (y := v) s).2.1
      rw [← hqe, huB0, mul_zero, zero_add] at hc
      exact pos_of_mul_pos_right (hc ▸ hqB) hs0.le
    exact tri_baryB_pos_no_exit hΔ hAB hBC hbn hq_tri hqA hqC hquv
      (openSegC_left_sub_right hquv) hvnot hvb hvB
  have hxy_or : (x = a ∨ x = c) ∨ (y = a ∨ y = c) := by
    rcases hres with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  rcases hxy_or with hxac | hyac
  · exact exit_ac hxac hqxy hdisjAB hdisjBC hb_not hnot.2 hyb
  · exact exit_ac hyac (openSegC_symm x y ▸ hqxy) (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not) hnot.1 hxb

private theorem tri_boundary_ac_no_cross {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hne_pair : ¬ ((a = x ∧ c = y) ∨ (a = y ∧ c = x)))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c}) (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) (hqac : q ∈ openSegC a c) (hqxy : q ∈ openSegC x y) :
    False := by
  rcases hqac with ⟨tq, htq0, htq1, hq_eq⟩
  have hcom := bary_combo (a := a) (b := b) (c := c) (x := a) (y := c) tq
  have hs := bary_self hΔ.ne'
  have hqA : 0 < baryA a b c q := by rw [hq_eq, hcom.1, hs.1.1, hs.2.2.1]; linarith only [htq1]
  have hqB : baryB a b c q = 0 := by rw [hq_eq, hcom.2.1, hs.1.2.1, hs.2.2.2.1]; ring
  have hqC : 0 < baryC a b c q := by
    rw [hq_eq, hcom.2.2, hs.1.2.2, hs.2.2.2.2]; linarith only [htq0]
  have hq_tri : q ∈ closedTri a b c :=
    (mem_closedTri_iff_bary hΔ).mpr ⟨hqA.le, hqB.symm.le, hqC.le⟩
  rcases hqxy with ⟨s, hs0, hs1, hqxy_eq⟩
  have hBc := (bary_combo (a := a) (b := b) (c := c) (x := x) (y := y) s).2.1
  rw [← hqxy_eq, hqB] at hBc
  rcases lt_trichotomy (baryB a b c y) 0 with hy_neg | hy_zero | hy_pos
  · have hx_pos : 0 < baryB a b c x := by nlinarith only [hs0, hs1, hy_neg, hBc]
    have hqyx : q ∈ openSegC y x := by rw [openSegC_symm]; exact ⟨s, hs0, hs1, hqxy_eq⟩
    exact tri_baryB_pos_no_exit hΔ (by rw [openSegC_symm]; exact hdisjAB)
      (by rw [openSegC_symm]; exact hdisjBC) (by rwa [openSegC_symm])
      hq_tri hqA hqC hqyx (openSegC_left_sub_right hqyx) hx_not hxb hx_pos
  · have hx_zero : baryB a b c x = 0 := by
      rw [hy_zero, mul_zero, add_zero] at hBc
      exact (mul_eq_zero.mp hBc.symm).resolve_left (sub_pos.mpr hs1).ne'
    exact tri_baryB_zero_collinear_false hΔ hxy hne_pair ha_not hc_not hx_not hy_not
      hx_zero hy_zero ⟨tq, htq0, htq1, hq_eq⟩ ⟨s, hs0, hs1, hqxy_eq⟩
  · exact tri_baryB_pos_no_exit hΔ hdisjAB hdisjBC hb_not hq_tri hqA hqC
      ⟨s, hs0, hs1, hqxy_eq⟩ (openSegC_left_sub_right ⟨s, hs0, hs1, hqxy_eq⟩)
      hy_not hyb hy_pos

private def IsLeftEmptyTri {V : Type*} (p : V → ℂ) (H : SimpleGraph V) (u v w : V) : Prop :=
  0 < zcross (p v - p u) (p w - p u) ∧ H.Adj u w ∧ H.Adj v w ∧
    ∀ z : V, z ≠ u → z ≠ v → z ≠ w → p z ∉ closedTri (p u) (p v) (p w)

private theorem leftTri_adj_side {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u v w a₀ : V} {m a₁ c₁ : ℂ} (huv : H.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hm : m = ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)
    (hw_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u))
    (hw_disj : ∀ c d : V, H.Adj c d →
      Disjoint (openSegC m (zpos D.pos w)) (openSegC (zpos D.pos c) (zpos D.pos d)))
    (ha₀ : a₀ = u ∨ a₀ = v)
    (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨
      (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hsub_tri : closedTri a₁ m c₁ ⊆ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w))
    (hsdiff_ok : ∀ y : V, zpos D.pos y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w)
    (hempty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w →
      zpos D.pos z ∉ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w)) :
    H.Adj a₀ w := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_seg : m ∈ openSegC (p u) (p v) := hm ▸ midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := hm ▸ midC_ne_zpos D huv
  by_contra hnadj
  have ha0w : a₀ ≠ w := ha₀.elim (fun h => h ▸ hwu.symm) (fun h => h ▸ hwv.symm)
  have seg_lh : ∀ {q : ℂ}, q ∈ openSegC (p a₀) (p w) → 0 < zcross (p v - p u) (q - p u) := by
    rintro q ⟨t, ht0, _, hqe⟩
    rw [hqe, zcross_sub_combo]
    rcases ha₀ with rfl | rfl
    · rw [sub_self, zcross_zero_right, mul_zero, zero_add]; exact mul_pos ht0 hw_lh
    · rw [zcross_self, mul_zero, zero_add]; exact mul_pos ht0 hw_lh
  rcases hmax a₀ w ha0w hnadj with ⟨z, _, hzw, hzseg⟩ | ⟨c, d, hcd, hnd⟩
  · have hz_segC : p z ∈ openSegC (p a₀) (p w) := (zpos_mem_openSegC_iff D.pos a₀ w z).mpr hzseg
    have hzlh : 0 < zcross (p v - p u) (p z - p u) := seg_lh hz_segC
    have hzu : z ≠ u := fun h => by
      rw [h, sub_self, zcross_zero_right] at hzlh; exact lt_irrefl 0 hzlh
    have hzv : z ≠ v := fun h => by rw [h, zcross_self] at hzlh; exact lt_irrefl 0 hzlh
    have hztri : p z ∈ closedTri (p u) (p v) (p w) := by
      rcases hz_segC with ⟨t, ht0, ht1, hzeq⟩
      have hs := closedTri_self hw_lh.le
      rcases ha₀ with rfl | rfl
      · exact hzeq ▸ closedTri_convex hs.1 hs.2.2 ht0.le ht1.le
      · exact hzeq ▸ closedTri_convex hs.2.1 hs.2.2 ht0.le ht1.le
    exact hempty z hzu hzv hzw hztri
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hqaw, hqcd⟩
    have hqac : q ∈ openSegC a₁ c₁ := by
      rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqaw
      · rw [openSegC_symm]; exact hqaw
    have hqlh : 0 < zcross (p v - p u) (q - p u) := seg_lh hqaw
    have hsne_uv : s(c, d) ≠ s(u, v) := fun heq => by
      have hquv : q ∈ openSegC (p u) (p v) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hqcd
        · rwa [openSegC_symm]
      exact hqlh.ne' (zcross_of_mem_openSegC hquv)
    have hsne_aw : s(c, d) ≠ s(a₀, w) := fun heq => hnadj <| by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd
      · exact hcd.symm
    have hne_pair : ¬ ((a₁ = p c ∧ c₁ = p d) ∨ (a₁ = p d ∧ c₁ = p c)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> apply hsne_aw <;> rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hp_inj h1.symm, hp_inj h2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hp_inj h1.symm, hp_inj h2.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hp_inj h2.symm, hp_inj h1.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hp_inj h2.symm, hp_inj h1.symm⟩)
    have hdisj_muv := hm ▸ openSegC_disjoint_mid_side D hdisj huv ha₀ hcd hsne_uv
    have hdisjAB : Disjoint (openSegC (p c) (p d)) (openSegC a₁ m) := by
      rcases hac with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hdisj_muv
      · rw [openSegC_symm (p w) m]; exact (hw_disj c d hcd).symm
    have hdisjBC : Disjoint (openSegC (p c) (p d)) (openSegC m c₁) := by
      rcases hac with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact (hw_disj c d hcd).symm
      · rw [openSegC_symm m (p a₀)]; exact hdisj_muv
    have ha₁_not : a₁ ∉ openSegC (p c) (p d) :=
      hac.elim (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hcd a₀)
        (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hcd w)
    have hc₁_not : c₁ ∉ openSegC (p c) (p d) :=
      hac.elim (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hcd w)
        (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hcd a₀)
    have hm_not : m ∉ openSegC (p c) (p d) := fun h =>
      Set.disjoint_left.mp (openSegC_disjoint_of_adj D hdisj hcd huv hsne_uv) h hm_seg
    have hnot_in : ∀ y : V, p y ∉ closedTri a₁ m c₁ \ {a₁, m, c₁} := fun y hy => by
      have hok := hsdiff_ok y hy
      exact hempty y hok.1 hok.2.1 hok.2.2 (hsub_tri hy.1)
    exact tri_boundary_ac_no_cross hΔ (fun h => hcd.ne (hp_inj h)) hne_pair
      hdisjAB hdisjBC ha₁_not hm_not hc₁_not (hnot_in c) (hnot_in d)
      (hm_not_v c).symm (hm_not_v d).symm hqac hqcd

private theorem leftTri_half_ray_cross_has_vertex {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v w a₀ z₀ x₂ y₂ : V} {m a₁ c₁ r₂ : ℂ}
    (huv : H.Adj u v) (hm : m = ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)
    (hw_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w))
      (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hw_nov : ∀ z : V, zpos D.pos z ∉ openSegC m (zpos D.pos w))
    (ha₀ : a₀ = u ∨ a₀ = v) (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨ (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hz0_tri : zpos D.pos z₀ ∈ closedTri a₁ m c₁) (hz0u : z₀ ≠ u) (hz0v : z₀ ≠ v) (hz0w : z₀ ≠ w)
    (hx₂y₂ : H.Adj x₂ y₂) (hr₂mz : r₂ ∈ openSegC m (zpos D.pos z₀))
    (hr₂xy : r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂))
    (hr₂_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u))
    (hm_nc : m ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂)) :
    zpos D.pos x₂ ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} ∨
      zpos D.pos y₂ ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_seg : m ∈ openSegC (p u) (p v) := hm ▸ midC_mem_openSegC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := fun z => hm ▸ midC_ne_zpos D huv z
  have hno_uv : p z₀ ∉ openSegC (p a₀) m := fun hy =>
    ha₀.elim (fun h => zpos_notMem_openSegC_of_adj D huv z₀ (openSegC_left_sub hm_seg (h ▸ hy)))
      (fun h => zpos_notMem_openSegC_of_adj D huv z₀
        (openSegC_left_sub_right hm_seg (openSegC_symm (p v) m ▸ (h ▸ hy))))
  have h_not_sides : p z₀ ∉ openSegC a₁ m ∧ p z₀ ∉ openSegC m c₁ := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hno_uv, hw_nov z₀⟩
    · exact ⟨fun h => hw_nov z₀ (by rwa [← openSegC_symm]),
        fun h => hno_uv (by rwa [openSegC_symm])⟩
  have hz0_ne_a0 : p z₀ ≠ p a₀ := fun h =>
    ha₀.elim (fun hu => hz0u (hp_inj (hu ▸ h))) (fun hv => hz0v (hp_inj (hv ▸ h)))
  have hz0A := baryA_pos_of_not_edge_bc hΔ hz0_tri (hm_not_v z₀).symm
    (hac.elim (fun h => h.2 ▸ fun he => hz0w (hp_inj he)) (fun h => h.2 ▸ hz0_ne_a0)) h_not_sides.2
  have hz0C := baryC_pos_of_not_edge_ab hΔ hz0_tri
    (hac.elim (fun h => h.1 ▸ hz0_ne_a0) (fun h => h.1 ▸ fun he => hz0w (hp_inj he)))
    (hm_not_v z₀).symm h_not_sides.1
  rcases hr₂mz with ⟨tr, htr0, htr1, hr2_eq⟩
  have hcom := bary_combo (a := a₁) (b := m) (c := c₁) (x := m) (y := p z₀) tr
  have hs := bary_self hΔ.ne'
  have hr2A : 0 < baryA a₁ m c₁ r₂ := by
    rw [hr2_eq, hcom.1, hs.2.1.1, mul_zero, zero_add]
    exact mul_pos htr0 hz0A
  have hr2B : 0 < baryB a₁ m c₁ r₂ := by
    rw [hr2_eq, hcom.2.1, hs.2.1.2.1, mul_one]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr htr1)
      (mul_nonneg htr0.le ((mem_closedTri_iff_bary hΔ).mp hz0_tri).2.1)
  have hr2C : 0 < baryC a₁ m c₁ r₂ := by
    rw [hr2_eq, hcom.2.2, hs.2.1.2.2, mul_zero, zero_add]
    exact mul_pos htr0 hz0C
  have hsne_uv : s(x₂, y₂) ≠ s(u, v) := fun heq =>
    hr₂_lh.ne' (zcross_of_mem_openSegC <| (Sym2.eq_iff.mp heq).elim
      (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hr₂xy) (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hr₂xy))
  have hdisj_ab : Disjoint (openSegC (p x₂) (p y₂)) (openSegC a₁ m) :=
    hac.elim (fun h => h.1 ▸ hm ▸ openSegC_disjoint_mid_side D hdisj huv ha₀ hx₂y₂ hsne_uv)
      (fun h => h.1 ▸ (openSegC_symm (p w) m ▸ (hw_disj x₂ y₂ hx₂y₂).symm))
  have hdisj_bc : Disjoint (openSegC (p x₂) (p y₂)) (openSegC m c₁) :=
    hac.elim (fun h => h.2 ▸ (hw_disj x₂ y₂ hx₂y₂).symm)
      (fun h => h.2 ▸ (openSegC_symm m (p a₀) ▸
        hm ▸ openSegC_disjoint_mid_side D hdisj huv ha₀ hx₂y₂ hsne_uv))
  exact tri_strict_inter_vertex_mem hΔ (fun h => hx₂y₂.ne (hp_inj h)) hdisj_ab hdisj_bc
    (hac.elim (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ a₀)
      (fun h => h.1 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ w)) hm_nc
    (hac.elim (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ w)
      (fun h => h.2 ▸ zpos_notMem_openSegC_of_adj D hx₂y₂ a₀))
    (hm_not_v x₂).symm (hm_not_v y₂).symm
    (hr2_eq ▸ closedTri_convex (closedTri_self hΔ.le).2.1 hz0_tri htr0.le htr1.le)
    hr2A hr2B hr2C hr₂xy

private theorem leftTri_half_empty {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v w a₀ z : V} {m a₁ c₁ : ℂ} (huv : H.Adj u v)
    (hm : m = ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v)
    (hw_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u))
    (hw_nov : ∀ y : V, zpos D.pos y ∉ openSegC m (zpos D.pos w))
    (hw_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w))
      (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hmin_contra : ∀ w' : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w' - zpos D.pos u) →
      (∀ y : V, zpos D.pos y ∉ openSegC m (zpos D.pos w')) →
      (∀ c d : V, H.Adj c d → Disjoint (openSegC m (zpos D.pos w'))
        (openSegC (zpos D.pos c) (zpos D.pos d))) →
      zpos D.pos w' ∈ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w) →
      w' ≠ u → w' ≠ v → w' ≠ w → False)
    (ha₀ : a₀ = u ∨ a₀ = v) (hΔ : 0 < zcross (m - a₁) (c₁ - a₁))
    (hac : (a₁ = zpos D.pos a₀ ∧ c₁ = zpos D.pos w) ∨ (a₁ = zpos D.pos w ∧ c₁ = zpos D.pos a₀))
    (hsub_tri : closedTri a₁ m c₁ ⊆ closedTri (zpos D.pos u) (zpos D.pos v) (zpos D.pos w))
    (hsdiff_ok : ∀ y : V, zpos D.pos y ∈ closedTri a₁ m c₁ \ {a₁, m, c₁} → y ≠ u ∧ y ≠ v ∧ y ≠ w)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) (hz₁ : zpos D.pos z ∈ closedTri a₁ m c₁) : False := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ y : V, m ≠ p y := fun y => hm ▸ midC_ne_zpos D huv y
  have hm0 : zcross (p v - p u) (m - p u) = 0 := hm ▸ zcross_mid_zero (p u) (p v)
  have hne_uv (y : V) (hy : 0 < zcross (p v - p u) (p y - p u)) : y ≠ u ∧ y ≠ v :=
    ⟨fun h => lt_irrefl (0 : ℝ) (by rwa [h, sub_self, zcross_zero_right] at hy),
     fun h => lt_irrefl (0 : ℝ) (by rwa [h, zcross_self] at hy)⟩
  have hnc_a0w : zcross (p a₀ - m) (p w - m) ≠ 0 := by
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [zcross_sub_swap]
      exact neg_ne_zero.mpr hΔ.ne'
    · rw [zcross_tri_rot (p w) m (p a₀)]
      exact hΔ.ne'
  have htri_a1c1 : triSet m (p a₀) (p w) = closedTri a₁ m c₁ := by
    dsimp only [triSet]
    rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hneg : ¬ 0 ≤ zcross (p a₀ - m) (p w - m) := by
        rw [zcross_sub_swap]
        linarith only [hΔ]
      rw [ite_eq_right hneg]
      exact (closedTri_rot_eq m (p w) (p a₀)).trans (closedTri_rot_eq (p w) (p a₀) m)
    · have hpos : 0 ≤ zcross (p a₀ - m) (p w - m) := by
        rw [zcross_tri_rot (p w) m (p a₀)]
        exact hΔ.le
      rw [ite_eq_left hpos]
      exact (closedTri_rot_eq m (p a₀) (p w)).trans (closedTri_rot_eq (p a₀) (p w) m)
  let S0 : Finset V := Finset.univ.filter fun y : V =>
    y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ p y ∈ closedTri a₁ m c₁
  rcases ray_closest_vertex p m S0 (fun y _ h => hm_not_v y h.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv, hzw, hz₁⟩) with
    ⟨z₀, hz0S0, _, _, hz0_close⟩
  obtain ⟨hz0u, hz0v, hz0w, hz0_tri⟩ := (Finset.mem_filter.mp hz0S0).2
  have hlh_of_mem {y : V} (hyu : y ≠ u) (hyv : y ≠ v) (hyt : p y ∈ closedTri (p u) (p v) (p w)) :
      0 < zcross (p v - p u) (p y - p u) := by
    have hC := baryC_pos_of_not_edge_ab hw_lh hyt (fun h => hyu (hp_inj h))
      (fun h => hyv (hp_inj h)) (zpos_notMem_openSegC_of_adj D huv y)
    rw [← (bary_mul (p u) (p v) (p w) (p y) hw_lh.ne').2.2]
    exact mul_pos hC hw_lh
  have hz0_lh := hlh_of_mem hz0u hz0v (hsub_tri hz0_tri)
  have hno_v_z0 : ∀ y : V, p y ∉ openSegC m (p z₀) := by
    rintro y ⟨t, ht0, ht1, hy_eq⟩
    have hylh : 0 < zcross (p v - p u) (p y - p u) := by
      rw [hy_eq, zcross_sub_combo, hm0, mul_zero, zero_add]
      exact mul_pos ht0 hz0_lh
    have ⟨hyu, hyv⟩ := hne_uv y hylh
    have hyw : y ≠ w := fun hyw => by
      have h1 : zcross (p w - m) (p a₀ - m) ≠ 0 := by
        rw [zcross_antisymm]
        exact neg_ne_zero.mpr hnc_a0w
      have hseg : p w ∈ openSegC m (p z₀) := hyw ▸ ⟨t, ht0, ht1, hy_eq⟩
      have h2 := not_z_mem_triSet_of_subseg h1 (c := p a₀) hseg
      rw [triSet_swap_bc hnc_a0w, htri_a1c1] at h2
      exact h2 hz0_tri
    exact hz0_close y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu, hyv, hyw,
      hy_eq ▸ closedTri_convex (closedTri_self hΔ.le).2.1 hz0_tri ht0.le ht1.le⟩)
      ⟨t, ht0, ht1, hy_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z₀)) (openSegC (p c) (p d))
  · rcases first_edge_crossing_leftHalf D hdisj huv hm hz0_lh hno_v_z0 hex with
      ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
    by_cases h_in_S0 : x₂ ∈ S0 ∨ y₂ ∈ S0
    · rcases exists_oriented_edge_of_or (p := p) h_in_S0 hx₂y₂ hr₂xy with
        ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
      obtain ⟨hc₂u, hc₂v, hc₂w, hc₂_tri⟩ := (Finset.mem_filter.mp hc₂S).2
      have hm_nc2 : m ∉ openSegC (p c₂) (p d₂) :=
        notMem_openSegC_of_mid_ray D hdisj huv (hm ▸ midC_mem_openSegC (p u) (p v)) hm0 hz0_lh
          hc₂d₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩)
      have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z₀) hr₂mz hr₂c₂d₂
        hm_not_v hno_v_z0 hm_nc2 (zpos_notMem_openSegC_of_adj D hc₂d₂ z₀)
      have hr₂_tri0 : r₂ ∈ closedTri a₁ m c₁ :=
        let ⟨_, ht0, ht1, h⟩ := hr₂mz
        h ▸ closedTri_convex (closedTri_self hΔ.le).2.1 hz0_tri ht0.le ht1.le
      rcases exists_unblocked_ray_in_tri D hdisj huv _ r₂ c₂ c₂ d₂ hc₂d₂ (Or.inl rfl) hr₂c₂d₂
          hr₂_lh (hlh_of_mem hc₂u hc₂v (hsub_tri hc₂_tri)) (hm ▸ hnc₂) (hm ▸ hmr₂) le_rfl with
        ⟨w', hw'T, hw'lh, hw'nov, hw'disj⟩
      have hw'tri0 : p w' ∈ closedTri a₁ m c₁ := htri_a1c1 ▸
        triSet_subset_of_vertices hnc₂ (htri_a1c1 ▸ (closedTri_self hΔ.le).2.1)
          (htri_a1c1 ▸ hr₂_tri0) (htri_a1c1 ▸ hc₂_tri) (hm.symm ▸ hw'T)
      have ⟨hw'u, hw'v⟩ := hne_uv w' hw'lh
      have hw'w : w' ≠ w := fun h => not_c_mem_triSet_of_sub hnc_a0w hnc₂ (htri_a1c1 ▸ hr₂_tri0)
        (htri_a1c1 ▸ hc₂_tri) (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy w)
        (fun heq => hc₂w (hp_inj heq)) (h ▸ hm.symm ▸ hw'T)
      exact hmin_contra w' hw'lh (hm.symm ▸ hw'nov) (hm.symm ▸ hw'disj) (hsub_tri hw'tri0)
        hw'u hw'v hw'w
    · push Not at h_in_S0
      rcases leftTri_half_ray_cross_has_vertex D hdisj huv hm hw_disj hw_nov ha₀ hΔ hac hz0_tri
          hz0u hz0v hz0w hx₂y₂ hr₂mz hr₂xy hr₂_lh hm_nc with hx2 | hy2
      · obtain ⟨h1, h2, h3⟩ := hsdiff_ok x₂ hx2
        exact h_in_S0.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hx2.1⟩)
      · obtain ⟨h1, h2, h3⟩ := hsdiff_ok y₂ hy2
        exact h_in_S0.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, hy2.1⟩)
  · push Not at hex
    exact hmin_contra z₀ hz0_lh hno_v_z0 hex (hsub_tri hz0_tri) hz0u hz0v hz0w

private theorem exists_adj_in_leftHalf {V : Type*} [Finite V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V, IsLeftEmptyTri (zpos D.pos) H u v w := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := ((1 / 2 : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v
  let good : Finset V := Finset.univ.filter fun w : V =>
    0 < zcross (p v - p u) (p w - p u) ∧ (∀ z : V, p z ∉ openSegC m (p w)) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w)) (openSegC (p c) (p d))
  let S (w : V) : Finset V := Finset.univ.filter fun z : V =>
    z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ p z ∈ closedTri (p u) (p v) (p w)
  have hgood_ne : good.Nonempty :=
    let ⟨w, h1, h2, h3⟩ := exists_unblocked_ray_from_mid D hdisj huv hw₀
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩⟩
  rcases Finset.exists_min_image good (fun w => (S w).card) hgood_ne with ⟨w, hwg, hmin⟩
  obtain ⟨hw_lh, hw_nov, hw_disj⟩ := (Finset.mem_filter.mp hwg).2
  have hp_inj := zpos_inj D.inj
  have hwu : w ≠ u := fun h => lt_irrefl (0 : ℝ) (by rwa [h, sub_self, zcross_zero_right] at hw_lh)
  have hwv : w ≠ v := fun h => lt_irrefl (0 : ℝ) (by rwa [h, zcross_self] at hw_lh)
  have hhalf_lt (w' : V) (hw'_lh : 0 < zcross (p v - p u) (p w' - p u))
      (hw'_nov : ∀ y : V, p y ∉ openSegC m (p w'))
      (hw'_disj : ∀ c d : V, H.Adj c d → Disjoint (openSegC m (p w')) (openSegC (p c) (p d)))
      (hw'tri : p w' ∈ closedTri (p u) (p v) (p w)) (hw'u : w' ≠ u) (hw'v : w' ≠ v)
      (hw'w : w' ≠ w) : False := by
    have htri_eq : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
    have htri'_eq : triSet (p u) (p v) (p w') = closedTri (p u) (p v) (p w') :=
      ite_eq_left hw'_lh.le
    have hs_w := closedTri_self hw_lh.le
    have hsub : closedTri (p u) (p v) (p w') ⊆ closedTri (p u) (p v) (p w) := by
      have h1 := triSet_subset_of_vertices hw'_lh.ne' (a := p u) (b := p v) (c := p w)
        (htri_eq ▸ hs_w.1) (htri_eq ▸ hs_w.2.1) (htri_eq ▸ hw'tri)
      rwa [htri_eq, htri'_eq] at h1
    have hnotw : p w ∉ closedTri (p u) (p v) (p w') := htri'_eq ▸
      not_c_mem_triSet_of_sub hw_lh.ne' hw'_lh.ne' (htri_eq ▸ hs_w.2.1) (htri_eq ▸ hw'tri)
        (fun h => hwv (hp_inj h.symm)) (fun h => hw'w (hp_inj h))
    have hss : S w' ⊂ S w := (Finset.ssubset_iff_of_subset fun z hz =>
      let ⟨h1, h2, _, h4⟩ := (Finset.mem_filter.mp hz).2
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, fun hzw => hnotw (hzw ▸ h4), hsub h4⟩).mpr
      ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'u, hw'v, hw'w, hw'tri⟩,
        fun h => (Finset.mem_filter.mp h).2.2.2.1 rfl⟩
    exact (Finset.card_lt_card hss).not_ge
      (hmin w' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'_lh, hw'_nov, hw'_disj⟩))
  have hposL : 0 < zcross (m - p u) (p w - p u) := by
    rw [zcross_mid_left (p u) (p v) (p w)]
    linarith only [hw_lh]
  have hposR : 0 < zcross (m - p w) (p v - p w) := by
    rw [zcross_tri_rot (p v) (p w) m, zcross_tri_rot m (p v) (p w),
      zcross_mid_right (p u) (p v) (p w)]
    linarith only [hw_lh]
  have hp_not_L : p u ∉ closedTri (p w) m (p v) := fun h => by
    have heq : zcross (m - p w) (p u - p w) = -(1 / 2 : ℝ) * zcross (p v - p u) (p w - p u) := by
      rw [zcross_tri_rot (p u) (p w) m, zcross_tri_rot m (p u) (p w),
        zcross_sub_swap (p u) m (p w), zcross_mid_left (p u) (p v) (p w)]
      ring
    linarith only [h.1, heq, hw_lh]
  have hp_not_R : p v ∉ closedTri (p u) m (p w) := fun h => by
    have heq : zcross (p w - m) (p v - m) = -(1 / 2 : ℝ) * zcross (p v - p u) (p w - p u) := by
      rw [zcross_antisymm, zcross_mid_right (p u) (p v) (p w)]
      ring
    linarith only [h.2.1, heq, hw_lh]
  have hs_w := closedTri_self hw_lh.le
  have hm_tri_w : m ∈ closedTri (p u) (p v) (p w) := by
    rw [show m = ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * p u + ((1 / 2 : ℝ) : ℂ) * p v by
      dsimp only [m]; norm_num]
    exact closedTri_convex hs_w.1 hs_w.2.1 (by norm_num) (by norm_num)
  have hsubL := closedTri_subset_of_vertices hposL hs_w.1 hm_tri_w hs_w.2.2
  have hsubR := closedTri_subset_of_vertices hposR hs_w.2.2 hm_tri_w hs_w.2.1
  have hsdiffL : ∀ y : V, p y ∈ closedTri (p u) m (p w) \ {p u, m, p w} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w := fun y ⟨hy1, hy2⟩ =>
    ⟨fun h => hy2 (Or.inl (congrArg p h)), fun h => hp_not_R (h ▸ hy1),
     fun h => hy2 (Or.inr (Or.inr (congrArg p h)))⟩
  have hsdiffR : ∀ y : V, p y ∈ closedTri (p w) m (p v) \ {p w, m, p v} →
      y ≠ u ∧ y ≠ v ∧ y ≠ w := fun y ⟨hy1, hy2⟩ =>
    ⟨fun h => hp_not_L (h ▸ hy1), fun h => hy2 (Or.inr (Or.inr (congrArg p h))),
     fun h => hy2 (Or.inl (congrArg p h))⟩
  have hempty : ∀ z : V, z ≠ u → z ≠ v → z ≠ w → p z ∉ closedTri (p u) (p v) (p w) :=
    fun z hzu hzv hzw hztri => by
      have htri_uvw : triSet (p u) (p v) (p w) = closedTri (p u) (p v) (p w) := ite_eq_left hw_lh.le
      rcases triSet_split_mid (u := p u) (v := p v) (w := p w) (m := m) rfl
          (htri_uvw.symm ▸ hztri) with hzL | hzR
      · have htri_umw : triSet (p u) m (p w) = closedTri (p u) m (p w) := ite_eq_left hposL.le
        exact leftTri_half_empty D hdisj huv rfl hw_lh hw_nov hw_disj hhalf_lt (Or.inl rfl) hposL
          (Or.inl ⟨rfl, rfl⟩) hsubL hsdiffL hzu hzv hzw (htri_umw ▸ hzL)
      · have htri_mv : triSet m (p v) (p w) = closedTri (p w) m (p v) := by
          dsimp only [triSet]
          have hpos' : 0 ≤ zcross (p v - m) (p w - m) := by
            rw [zcross_tri_rot (p w) m (p v)]
            exact hposR.le
          rw [ite_eq_left hpos']
          exact (closedTri_rot_eq m (p v) (p w)).trans (closedTri_rot_eq (p v) (p w) m)
        exact leftTri_half_empty D hdisj huv rfl hw_lh hw_nov hw_disj hhalf_lt (Or.inr rfl) hposR
          (Or.inr ⟨rfl, rfl⟩) hsubR hsdiffR hzu hzv hzw (htri_mv ▸ hzR)
  exact ⟨w, hw_lh,
    leftTri_adj_side D hdisj hmax huv hwu hwv rfl hw_lh hw_disj (Or.inl rfl) hposL
      (Or.inl ⟨rfl, rfl⟩) hsubL hsdiffL hempty,
    leftTri_adj_side D hdisj hmax huv hwu hwv rfl hw_lh hw_disj (Or.inr rfl) hposR
      (Or.inr ⟨rfl, rfl⟩) hsubR hsdiffR hempty, hempty⟩

private theorem exists_adj_in_leftHalf_unique {V : Type*}
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v w₁ w₂ : V} (huv : H.Adj u v)
    (hw₁ : IsLeftEmptyTri (zpos D.pos) H u v w₁)
    (hw₂ : IsLeftEmptyTri (zpos D.pos) H u v w₂) :
    w₁ = w₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  by_contra hne
  have hlt_contra : ∀ {a b : V}, IsLeftEmptyTri p H u v a → IsLeftEmptyTri p H u v b →
      a ≠ b → 0 < zcross (p a - p u) (p b - p u) → False := by
    intro a b ha hb hab hlt
    rcases le_or_gt 0 (zcross (p b - p v) (p a - p v)) with hle | hgt
    · exact hb.2.2.2 a ha.2.1.ne' ha.2.2.1.ne' hab
        ⟨ha.1.le, hle, zcross_tri_rot (p a) (p b) (p u) ▸ zcross_tri_rot (p u) (p a) (p b) ▸ hlt.le⟩
    · let A := zcross (p v - p u) (p a - p u)
      let B := zcross (p v - p u) (p b - p u)
      let C := zcross (p a - p u) (p b - p u)
      have hD : 0 < A + C - B := by
        have hID : A + C - B = -zcross (p b - p v) (p a - p v) := by
          simp only [A, B, C, zcross, Complex.sub_re, Complex.sub_im]; ring
        linarith only [hgt, hID]
      have hden : 0 < A + C := add_pos ha.1 hlt
      let t := B / (A + C); let s := A / (A + C)
      have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith only [hD])
      have hs1 : s < 1 := (div_lt_one hden).mpr (by linarith only [hlt])
      have hq_eq : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a =
          ((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p b := by
        have hcr : ((A + C : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a -
            (((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p b)) = 0 := by
          apply Complex.ext <;>
            simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
              Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] <;>
            dsimp only [t, s] <;> field_simp [hden.ne'] <;>
            simp only [A, B, C, zcross, Complex.sub_re, Complex.sub_im] <;> ring
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp hcr).resolve_left (Complex.ofReal_ne_zero.mpr hden.ne'))
      have hqu : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a ∈ openSegC (p u) (p a) :=
        ⟨t, div_pos hb.1 hden, ht1, rfl⟩
      have hqv : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p a ∈ openSegC (p v) (p b) :=
        ⟨s, div_pos ha.1 hden, hs1, hq_eq⟩
      have hsne : s(u, a) ≠ s(v, b) := by
        simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h1 _ => huv.ne h1, fun h1 _ => hb.2.1.ne h1⟩
      rw [mem_openSegC_iff_openSegment] at hqu hqv
      exact Set.disjoint_left.mp (hdisj u a v b ha.2.1 hb.2.2.1 hsne) hqu hqv
  rcases lt_trichotomy (zcross (p w₁ - p u) (p w₂ - p u)) 0 with hlt | heq | hgt
  · exact hlt_contra hw₂ hw₁ (Ne.symm hne) (by rw [zcross_antisymm]; linarith only [hlt])
  · let t₁ := zcross (p v - p u) (p w₁ - p u); let t₂ := zcross (p v - p u) (p w₂ - p u)
    have hvec : (t₂ : ℂ) * (p w₁ - p u) = (t₁ : ℂ) * (p w₂ - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im] at heq
      apply Complex.ext <;>
        simp only [t₁, t₂, zcross, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
      · linear_combination ((p v).re - (p u).re) * heq
      · linear_combination ((p v).im - (p u).im) * heq
    have hseg_contra : ∀ {x y : V} {tx ty : ℝ}, 0 < tx → 0 < ty → tx < ty →
        (ty : ℂ) * (p x - p u) = (tx : ℂ) * (p y - p u) → H.Adj u y → False := by
      intro x y tx ty htx hty hlt hv hadj
      have htyc : (ty : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hty.ne'
      have hseg : p x ∈ openSegC (p u) (p y) := by
        refine ⟨tx / ty, div_pos htx hty, (div_lt_one hty).mpr hlt, ?_⟩
        apply mul_left_cancel₀ htyc
        push_cast
        have hmul : (ty : ℂ) * ((1 - (tx : ℂ) / (ty : ℂ)) * p u + (tx : ℂ) / (ty : ℂ) * p y) =
            (ty : ℂ) * p u + (tx : ℂ) * (p y - p u) := by
          field_simp [htyc]; ring
        linear_combination hv - hmul
      exact zpos_notMem_openSegC_of_adj D hadj x hseg
    rcases lt_trichotomy t₁ t₂ with h12 | h12 | h12
    · exact hseg_contra hw₁.1 hw₂.1 h12 hvec hw₂.2.1
    · have hpeq : p w₁ = p w₂ := by
        rw [h12] at hvec
        have hsub : (t₂ : ℂ) * (p w₁ - p w₂) = 0 := by linear_combination hvec
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr hw₂.1.ne'))
      exact hne (hp_inj hpeq)
    · exact hseg_contra hw₂.1 hw₁.1 h12 hvec.symm hw₁.2.1
  · exact hlt_contra hw₁ hw₂ hne hgt

private theorem no_neighbor_between_of_leftTri {V : Type*}
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    {u v w v' : V} (hw : IsLeftEmptyTri (zpos D.pos) H u v w) (hadj : H.Adj u v')
    (h1 : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos v' - zpos D.pos u))
    (h2 : 0 < zcross (zpos D.pos v' - zpos D.pos u) (zpos D.pos w - zpos D.pos u)) :
    False := by
  let p := zpos D.pos
  have hv'u : v' ≠ u := hadj.ne'
  have hv'v : v' ≠ v := fun h => by
    rw [h] at h1; simp only [zcross] at h1; linarith
  have hv'w : v' ≠ w := fun h => by
    rw [h] at h2; simp only [zcross] at h2; linarith
  have hnot_tri : p v' ∉ closedTri (p u) (p v) (p w) := hw.2.2.2 v' hv'u hv'v hv'w
  have hm := bary_mul (p u) (p v) (p w) (p v') hw.1.ne'
  have hbC : 0 < baryC (p u) (p v) (p w) (p v') :=
    (mul_pos_iff_of_pos_right hw.1).mp (hm.2.2.symm ▸ h1)
  have hbB : 0 < baryB (p u) (p v) (p w) (p v') := by
    refine (mul_pos_iff_of_pos_right hw.1).mp ?_
    rw [hm.2.1]
    have : zcross (p u - p w) (p v' - p w) = zcross (p v' - p u) (p w - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hbA : baryA (p u) (p v) (p w) (p v') < 0 := by
    by_contra hge
    exact hnot_tri ((mem_closedTri_iff_bary hw.1).mpr ⟨not_lt.mp hge, hbB.le, hbC.le⟩)
  have hsum_gt : 1 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by
    dsimp only [baryA] at hbA; linarith
  have hden : 0 < baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v') := by linarith
  let t := 1 / (baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v'))
  let s := baryC (p u) (p v) (p w) (p v') /
    (baryB (p u) (p v) (p w) (p v') + baryC (p u) (p v) (p w) (p v'))
  have hrep := bary_repr hw.1.ne' (p v')
  have hq_eq : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' =
      ((1 - s : ℝ) : ℂ) * p v + (s : ℂ) * p w := by
    nth_rw 1 [hrep]
    dsimp only [t, s, baryA]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero] <;>
      field_simp [hden.ne'] <;> ring
  have hqu : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p u) (p v') :=
    ⟨t, div_pos zero_lt_one hden, (div_lt_one hden).mpr hsum_gt, rfl⟩
  have hqv : ((1 - t : ℝ) : ℂ) * p u + (t : ℂ) * p v' ∈ openSegC (p v) (p w) :=
    ⟨s, div_pos hbC hden, (div_lt_one hden).mpr (by linarith), hq_eq⟩
  have huv_ne : u ≠ v := fun h => by
    rw [h, sub_self, zcross, Complex.zero_re, Complex.zero_im] at h1; linarith
  have hsne : s(u, v') ≠ s(v, w) := by
    simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    exact ⟨fun h _ => huv_ne h, fun h _ => hw.2.1.ne h⟩
  rw [mem_openSegC_iff_openSegment] at hqu hqv
  exact Set.disjoint_left.mp (hdisj u v' v w hadj hw.2.2.1 hsne) hqu hqv

private theorem dirAngle_self {d₀ : ℂ} (hd : d₀ ≠ 0) : dirAngle d₀ d₀ = 0 := by
  simp [dirAngle, div_self hd]

private theorem dirAngle_real_mul {d₀ x : ℂ} {r : ℝ} (hr : 0 < r) :
    dirAngle d₀ ((r : ℂ) * x) = dirAngle d₀ x := by
  rw [dirAngle, dirAngle, mul_div_assoc, Complex.arg_ofReal_mul hr _]

private theorem dirAngle_eq_angle_of_nonneg {d₀ a : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hc : 0 ≤ zcross d₀ a) :
    dirAngle d₀ a = InnerProductGeometry.angle d₀ a := by
  have him : 0 ≤ (a / d₀).im := by rw [zcross_div hd]; exact div_nonneg hc (sq_nonneg _)
  have harg : 0 ≤ Complex.arg (a / d₀) := Complex.arg_nonneg_iff.mpr him
  rw [angle_eq_arg_div hd ha hc]
  simp [dirAngle, harg]

private theorem im_div_eq_norm_mul_sin_sub_dirAngle {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hba : dirAngle d₀ a ≤ dirAngle d₀ b)
    (hdiff : dirAngle d₀ b - dirAngle d₀ a ≤ Real.pi) :
    (b / a).im = ‖b / a‖ * Real.sin (dirAngle d₀ b - dirAngle d₀ a) := by
  set δ := dirAngle d₀ b - dirAngle d₀ a
  have hcoe : (δ : Real.Angle) = (Complex.arg (b / a) : Real.Angle) := by
    rw [Real.Angle.coe_sub, dirAngle_coe_angle, dirAngle_coe_angle,
      ← Complex.arg_div_coe_angle (div_ne_zero hb hd) (div_ne_zero ha hd),
      div_div_div_cancel_right₀ hd]
  have hmod : ((Complex.arg (b / a) - δ : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, hcoe, sub_self]
  have harg_eq : Complex.arg (b / a) = δ := by
    have hgt := Complex.neg_pi_lt_arg (b / a)
    have hle := Complex.arg_le_pi (b / a)
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hba
    have hx := real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  rw [← harg_eq, Complex.sin_arg]
  have hnb : ‖b / a‖ ≠ 0 := norm_ne_zero_iff.mpr (div_ne_zero hb ha)
  field_simp

private theorem zcross_nonneg_of_dirAngle_le {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a ≤ dirAngle d₀ b) (hbp : dirAngle d₀ b ≤ Real.pi) :
    0 ≤ zcross a b := by
  have hla := (dirAngle_mem_Ico d₀ a).1
  have hδ0 : 0 ≤ dirAngle d₀ b - dirAngle d₀ a := sub_nonneg.mpr hba
  have hδp : dirAngle d₀ b - dirAngle d₀ a ≤ Real.pi := by linarith
  have him := im_div_eq_norm_mul_sin_sub_dirAngle hd ha hb hba hδp
  have hsin : 0 ≤ Real.sin (dirAngle d₀ b - dirAngle d₀ a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδp
  have hmul := mul_nonneg (norm_nonneg (b / a)) hsin
  rw [← him, zcross_div ha] at hmul
  have ha2 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  exact (div_nonneg_iff.mp hmul).elim (fun h => h.1) fun ⟨_, h2⟩ => by
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    exact False.elim (hna (sq_eq_zero_iff.mp (le_antisymm h2 ha2)))

private theorem zcross_pos_of_dirAngle_lt {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a < dirAngle d₀ b) (hdiff : dirAngle d₀ b - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have hδ0 : 0 < dirAngle d₀ b - dirAngle d₀ a := sub_pos.mpr hba
  have him := im_div_eq_norm_mul_sin_sub_dirAngle hd ha hb hba.le hdiff.le
  have hsin : 0 < Real.sin (dirAngle d₀ b - dirAngle d₀ a) :=
    Real.sin_pos_of_pos_of_lt_pi hδ0 hdiff
  have hmul := mul_pos (norm_pos_iff.mpr (div_ne_zero hb ha)) hsin
  rw [← him, zcross_div ha] at hmul
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha)
  exact (div_pos_iff.mp hmul).elim (fun h => h.1) fun ⟨_, h2⟩ => False.elim (ha2.not_gt h2)

private theorem dirAngle_le_of_zcross_nonneg {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_lt : dirAngle d₀ a < Real.pi)
    (hc : 0 ≤ zcross a b) : dirAngle d₀ a ≤ dirAngle d₀ b := by
  by_contra hlt
  have hgt : dirAngle d₀ b < dirAngle d₀ a := not_le.mp hlt
  have hpos := zcross_pos_of_dirAngle_lt hd hb ha hgt
    (by linarith [(dirAngle_mem_Ico d₀ b).1, ha_lt])
  have hneg : zcross b a = -zcross a b := by simp only [zcross]; ring
  linarith

private theorem dirAngle_lt_of_zcross_pos {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_le : dirAngle d₀ a ≤ Real.pi)
    (hc : 0 < zcross a b) : dirAngle d₀ a < dirAngle d₀ b := by
  by_contra hlt
  have hle : dirAngle d₀ b ≤ dirAngle d₀ a := not_lt.mp hlt
  have hpos := zcross_nonneg_of_dirAngle_le hd hb ha hle ha_le
  have hneg : zcross b a = -zcross a b := by simp only [zcross]; ring
  linarith

private theorem angle_add_angle_eq_of_nonneg_zcross {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ zcross a b) (hbc : 0 ≤ zcross b c) (hac : 0 ≤ zcross a c)
    (hle : InnerProductGeometry.angle a b ≤ InnerProductGeometry.angle a c) :
    InnerProductGeometry.angle a b + InnerProductGeometry.angle b c =
      InnerProductGeometry.angle a c := by
  have hab_arg := angle_eq_arg_div ha hb hab
  have hbc_arg := angle_eq_arg_div hb hc hbc
  have hac_arg := angle_eq_arg_div ha hc hac
  have hcoe :
      ((InnerProductGeometry.angle a b + InnerProductGeometry.angle b c -
        InnerProductGeometry.angle a c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, hab_arg, hbc_arg, hac_arg,
      ← Complex.arg_mul_coe_angle (div_ne_zero hb ha) (div_ne_zero hc hb),
      show (b / a) * (c / b) = c / a by field_simp [hb], sub_self]
  have h01 := InnerProductGeometry.angle_nonneg a b
  have h02 := InnerProductGeometry.angle_nonneg b c
  have h12 := InnerProductGeometry.angle_le_pi b c
  have h13 := InnerProductGeometry.angle_le_pi a c
  have hx := real_eq_zero_of_coe_angle_eq_zero hcoe
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

private theorem complex_eq_scale_of_arg_eq {a b : ℂ} (ha : a ≠ 0)
    (harg : Complex.arg a = Complex.arg b) :
    b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * a := by
  have ha_norm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have h1 : (‖a‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) = a :=
    harg ▸ Complex.norm_mul_exp_arg_mul_I a
  have h2 : (‖b‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) = b :=
    Complex.norm_mul_exp_arg_mul_I b
  have heq : ((‖b‖ / ‖a‖ : ℝ) : ℂ) * ((‖a‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I)) =
      (‖b‖ : ℂ) * Complex.exp (Complex.arg b * Complex.I) := by
    push_cast
    rw [← mul_assoc, div_mul_cancel₀ _ ha_norm]
  rw [h1, h2] at heq
  exact heq.symm

private theorem neighbor_dirAngle_inj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {u x y : V} {d₀ : ℂ} (hd₀ : d₀ ≠ 0)
    (hx : H.Adj u x) (hy : H.Adj u y)
    (heq : dirAngle d₀ (zpos D.pos x - zpos D.pos u) =
      dirAngle d₀ (zpos D.pos y - zpos D.pos u)) :
    x = y := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hvx : p x - p u ≠ 0 := sub_ne_zero.mpr (fun h => hx.ne' (hp_inj h))
  have hvy : p y - p u ≠ 0 := sub_ne_zero.mpr (fun h => hy.ne' (hp_inj h))
  have hcoe : ((Complex.arg ((p x - p u) / d₀) -
      Complex.arg ((p y - p u) / d₀) : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, ← dirAngle_coe_angle, ← dirAngle_coe_angle, heq, sub_self]
  have hxgt := Complex.neg_pi_lt_arg ((p x - p u) / d₀)
  have hxle := Complex.arg_le_pi ((p x - p u) / d₀)
  have hygt := Complex.neg_pi_lt_arg ((p y - p u) / d₀)
  have hyle := Complex.arg_le_pi ((p y - p u) / d₀)
  have harg : Complex.arg ((p x - p u) / d₀) = Complex.arg ((p y - p u) / d₀) := by
    have hz := real_eq_zero_of_coe_angle_eq_zero hcoe (by linarith) (by linarith)
    linarith
  let r := ‖(p y - p u) / d₀‖ / ‖(p x - p u) / d₀‖
  have hr : 0 < r := div_pos
    (norm_pos_iff.mpr (div_ne_zero hvy hd₀))
    (norm_pos_iff.mpr (div_ne_zero hvx hd₀))
  have hvec : p y - p u = (r : ℂ) * (p x - p u) := by
    have hdiv := complex_eq_scale_of_arg_eq (div_ne_zero hvx hd₀) harg
    calc p y - p u = ((p y - p u) / d₀) * d₀ := by field_simp [hd₀]
      _ = ((r : ℂ) * ((p x - p u) / d₀)) * d₀ := by rw [hdiv]
      _ = (r : ℂ) * (p x - p u) := by field_simp [hd₀]
  rcases lt_trichotomy r 1 with hrlt | hreq | hrgt
  · have hy_seg : p y ∈ openSegC (p u) (p x) := ⟨r, hr, hrlt, by
      have : p y = p u + (r : ℂ) * (p x - p u) := by linear_combination hvec
      rw [this]; apply Complex.ext <;> simp <;> ring⟩
    exact False.elim
      (D.no_vertex_on_edge u x y hx ((zpos_mem_openSegC_iff D.pos u x y).mp hy_seg))
  · have hpxy : p y = p x := by
      have : p y - p u = p x - p u := by rw [hvec, hreq, Complex.ofReal_one, one_mul]
      exact sub_left_inj.mp this
    exact (hp_inj hpxy).symm
  · have hinv0 : 0 < 1 / r := div_pos zero_lt_one hr
    have hinv1 : 1 / r < 1 := (div_lt_one hr).mpr hrgt
    have hx_seg : p x ∈ openSegC (p u) (p y) := ⟨1 / r, hinv0, hinv1, by
      have : p x - p u = ((1 / r : ℝ) : ℂ) * (p y - p u) := by
        rw [hvec]; push_cast; field_simp [hr.ne']
      have h1 : p x = p u + ((1 / r : ℝ) : ℂ) * (p y - p u) := by linear_combination this
      rw [h1]; apply Complex.ext <;> simp <;> ring⟩
    exact False.elim
      (D.no_vertex_on_edge u y x hy ((zpos_mem_openSegC_iff D.pos u y x).mp hx_seg))

private theorem zcross_noncollinear_left {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (huv : u ≠ v)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u)) :
    ∃ w : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) := by
  by_contra hnot
  push Not at hnot
  have hzero : ∀ z : V,
      cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos z) (D.pos u)) = 0 := fun z => by
    rw [← zcross_eq_cross2]
    exact le_antisymm (hnot z) (hleft z)
  apply hnoncol
  intro a b c
  have huv_pos : D.pos u ≠ D.pos v := fun h => huv (D.inj h)
  have ha := line_coord_repr huv_pos (hzero a)
  have hb := line_coord_repr huv_pos (hzero b)
  have hc := line_coord_repr huv_pos (hzero c)
  rw [ha, hb, hc]
  simp only [cross2, sub2]
  ring

private theorem adj_of_hull_seg_empty {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u w : V} (huw : u ≠ w)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos w - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hnobet : ∀ z : V, zpos D.pos z ∉ openSegC (zpos D.pos u) (zpos D.pos w)) :
    H.Adj u w := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  by_contra hnadj
  rcases hmax u w huw hnadj with ⟨z, _, _, hzseg⟩ | ⟨a, b, hab, hnd⟩
  · exact hnobet z ((zpos_mem_openSegC_iff D.pos u w z).mpr hzseg)
  · rcases exists_mem_openSegC_of_not_disjoint D hnd with ⟨q, hquw, hqab⟩
    have hq0 : zcross (p w - p u) (q - p u) = 0 := zcross_of_mem_openSegC hquw
    have hcol : zcross (p w - p u) (p a - p u) = 0 ∧ zcross (p w - p u) (p b - p u) = 0 := by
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
      · rw [hp_inj h1, hp_inj h2]; exact hab
      · rw [hp_inj h1, hp_inj h2]; exact hab.symm
    rcases mem_openSegC_or_of_collinear_inter (fun h => huw (hp_inj h))
        (fun h => hab.ne (hp_inj h)) hne_pair hcol ⟨q, hquw, hqab⟩ with h | h | h | h
    · exact hnobet a h
    · exact hnobet b h
    · exact D.no_vertex_on_edge a b u hab ((zpos_mem_openSegC_iff D.pos a b u).mp h)
    · exact D.no_vertex_on_edge a b w hab ((zpos_mem_openSegC_iff D.pos a b w).mp h)

private def IsHullEdge {V : Type*} (p : V → ℂ) (u v : V) : Prop :=
  u ≠ v ∧ ∀ z : V, 0 ≤ zcross (p v - p u) (p z - p u)

private theorem exists_hullStep_from_ray {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (v : V) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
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
  have hw_f := Finset.mem_filter.mp hw_S1
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_f.1).1
  have hw_dir : ∀ z : V, z ≠ v →
      dirAngle d₀ (p w - p v) ≤ dirAngle d₀ (p z - p v) := fun z hzv => by
    rw [hw_f.2]
    exact hm1_min z (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩)
  have hw_lt_pi : dirAngle d₀ (p w - p v) < Real.pi :=
    lt_of_le_of_lt (hw_dir z₀ hz₀_v) hz₀_lt_pi
  have hleft : ∀ z : V, 0 ≤ zcross (p w - p v) (p z - p v) := fun z => by
    by_cases hzv : z = v
    · rw [hzv, sub_self, show zcross (p w - p v) 0 = 0 by simp [zcross]]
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
      rw [hz_eq]; apply Complex.ext <;> simp <;> ring
    have hdz : dirAngle d₀ (p z - p v) = dirAngle d₀ (p w - p v) := by
      rw [hsub, dirAngle_real_mul ht0]
    have hzS1 : z ∈ S₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩, hdz.trans hw_f.2⟩
    have hns : Complex.normSq (p z - p v) = t ^ 2 * Complex.normSq (p w - p v) := by
      rw [hsub, Complex.normSq_mul, Complex.normSq_ofReal]; ring
    have hpos_ns : 0 < Complex.normSq (p w - p v) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => hwv (hp_inj h))
    have ht2 : t ^ 2 < 1 := by nlinarith
    have hlt_ns : Complex.normSq (p z - p v) < Complex.normSq (p w - p v) := by
      rw [hns]; nlinarith
    exact hlt_ns.not_ge (hw_min z hzS1)
  have hadj : H.Adj v w := adj_of_hull_seg_empty D hmax hwv.symm hleft hnobet
  exact ⟨w, ⟨hwv.symm, hleft⟩, hadj, hw_lt_pi, hw_dir⟩

private theorem exists_hullStart {V : Type*} [Fintype V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hn : 3 ≤ Fintype.card V) :
    ∃ v₀ v₁ : V, IsHullEdge (zpos D.pos) v₀ v₁ ∧ H.Adj v₀ v₁ ∧
      (∀ z : V, z ≠ v₀ → dirAngle (zpos D.pos v₁ - zpos D.pos v₀)
        (zpos D.pos z - zpos D.pos v₀) < Real.pi) := by
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hne_univ : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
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
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    exact Finset.card_pos.mp hcard
  have hdir_Ico : ∀ z : V, z ≠ v₀ → dirAngle (1 : ℂ) (p z - p v₀) ∈ Set.Ico 0 Real.pi := by
    intro z hzv
    have hm := hv0_min z
    have hne : p z - p v₀ ≠ 0 := sub_ne_zero.mpr (fun h => hzv (hp_inj h))
    have him : 0 ≤ ((p z - p v₀) / (1 : ℂ)).im := by
      simp only [div_one, Complex.sub_im]; linarith [hm.1]
    have hlt_pi : Complex.arg ((p z - p v₀) / (1 : ℂ)) < Real.pi := by
      rw [div_one, Complex.arg_lt_pi_iff]
      by_cases him0 : (p z - p v₀).im = 0
      · left
        have heq_im : (p v₀).im = (p z).im := by
          simp only [Complex.sub_im] at him0; linarith
        simp only [Complex.sub_re]; linarith [hm.2 heq_im]
      · exact Or.inr him0
    have hnn : 0 ≤ Complex.arg ((p z - p v₀) / (1 : ℂ)) := Complex.arg_nonneg_iff.mpr him
    dsimp only [dirAngle]
    rw [ite_eq_left hnn]
    exact ⟨hnn, hlt_pi⟩
  let z₀ := hS0_ne.choose
  have hz₀_v : z₀ ≠ v₀ := (Finset.mem_erase.mp hS0_ne.choose_spec).1
  rcases exists_hullStep_from_ray D hmax v₀ 1 one_ne_zero
      (fun z hzv => (hdir_Ico z hzv).2.le) z₀ hz₀_v (hdir_Ico z₀ hz₀_v).2 with
    ⟨v₁, hv1_hull, hadj, _, hv1_dir⟩
  have hv1_ne : v₁ ≠ v₀ := hv1_hull.1.symm
  have hleft := hv1_hull.2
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
        have hneg : zcross (p z - p v₀) (p v₁ - p v₀) = -zcross (p v₁ - p v₀) (p z - p v₀) := by
          simp only [zcross]; ring
        linarith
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

private theorem exists_hullNext {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (hhull : IsHullEdge (zpos D.pos) u v) :
    ∃ w : V, IsHullEdge (zpos D.pos) v w ∧ H.Adj v w ∧
      dirAngle (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos v) < Real.pi := by
  have := Fintype.ofFinite V
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have huv_ne : u ≠ v := hhull.1
  have hduv : p v - p u ≠ 0 := sub_ne_zero.mpr fun h => huv_ne (hp_inj h).symm
  have hleft_v : ∀ z : V, 0 ≤ zcross (p v - p u) (p z - p v) := fun z => by
    have hz : zcross (p v - p u) (p z - p v) = zcross (p v - p u) (p z - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
    rw [hz]; exact hhull.2 z
  have hdir_Icc : ∀ z : V, z ≠ v → dirAngle (p v - p u) (p z - p v) ∈ Set.Icc 0 Real.pi := by
    intro z hzv
    have hdz : p z - p v ≠ 0 := sub_ne_zero.mpr fun h => hzv (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hduv hdz (hleft_v z)]
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rcases zcross_noncollinear_left D hnoncol huv_ne hhull.2 with ⟨z₀, hz₀⟩
  have hz₀_v : z₀ ≠ v := fun h => by
    rw [h] at hz₀; simp only [zcross, Complex.sub_re, Complex.sub_im] at hz₀; linarith
  have hz₀_lt_pi : dirAngle (p v - p u) (p z₀ - p v) < Real.pi := by
    have hdz : p z₀ - p v ≠ 0 := sub_ne_zero.mpr fun h => hz₀_v (hp_inj h)
    rw [dirAngle_eq_angle_of_nonneg hduv hdz (hleft_v z₀),
      angle_eq_arg_div hduv hdz (hleft_v z₀), Complex.arg_lt_pi_iff]
    right
    rw [zcross_div hduv]
    have hzpos : 0 < zcross (p v - p u) (p z₀ - p v) := by
      have : zcross (p v - p u) (p z₀ - p v) = zcross (p v - p u) (p z₀ - p u) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
      linarith
    exact (div_pos hzpos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr hduv))).ne'
  rcases exists_hullStep_from_ray D hmax v (p v - p u) hduv
      (fun z hzv => (hdir_Icc z hzv).2) z₀ hz₀_v hz₀_lt_pi with
    ⟨w, hw_hull, hadj, hw_lt_pi, _⟩
  exact ⟨w, hw_hull, hadj, hw_lt_pi⟩

private theorem exists_pos_scale_of_zcross_nonneg {a₁ a₂ z₀ : ℂ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hz12 : 0 ≤ zcross a₁ a₂) (hz21 : 0 ≤ zcross a₂ a₁) (hz0_ne : zcross a₁ z₀ ≠ 0)
    (hz0_prod : 0 ≤ zcross a₁ z₀ * zcross a₂ z₀) :
    ∃ t : ℝ, 0 < t ∧ a₂ = (t : ℂ) * a₁ := by
  have hzc0 : zcross a₁ a₂ = 0 := by
    have hneg : zcross a₂ a₁ = -zcross a₁ a₂ := by simp only [zcross]; ring
    linarith
  have him0 : (a₂ / a₁).im = 0 := by rw [zcross_div ha₁, hzc0, zero_div]
  let t := (a₂ / a₁).re
  have hdiv_eq : a₂ / a₁ = (t : ℂ) := by apply Complex.ext <;> simp [t, him0]
  have hvec : a₂ = (t : ℂ) * a₁ := by
    calc a₂ = (a₂ / a₁) * a₁ := by field_simp [ha₁]
      _ = (t : ℂ) * a₁ := by rw [hdiv_eq]
  have ht_ne : t ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, zero_mul] at hvec; exact ha₂ hvec
  rcases lt_or_gt_of_ne ht_ne with htneg | htpos
  · exfalso
    have heq : zcross a₂ z₀ = t * zcross a₁ z₀ := by
      rw [hvec]; simp only [zcross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, zero_mul, add_zero]; ring
    have hsq : 0 < zcross a₁ z₀ ^ 2 := sq_pos_of_ne_zero hz0_ne
    rw [heq] at hz0_prod
    nlinarith
  · exact ⟨t, htpos, hvec⟩

private theorem isHullEdge_collinear_contra {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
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

private theorem adj_eq_of_isHullEdge_eq_fst {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u w₁ w₂ : V} (hw₁ : IsHullEdge (zpos D.pos) u w₁) (hw₂ : IsHullEdge (zpos D.pos) u w₂)
    (hadj1 : H.Adj u w₁) (hadj2 : H.Adj u w₂) :
    w₁ = w₂ :=
  isHullEdge_collinear_contra D hnoncol hw₁.1 hw₂.1 hadj1 hadj2 hw₁.2 hw₂.2

private theorem adj_eq_of_isHullEdge_eq_snd {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u₁ u₂ v : V} (hu₁ : IsHullEdge (zpos D.pos) u₁ v) (hu₂ : IsHullEdge (zpos D.pos) u₂ v)
    (hadj1 : H.Adj u₁ v) (hadj2 : H.Adj u₂ v) :
    u₁ = u₂ := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hd1 : p u₁ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₁.1 (hp_inj h)
  have hd2 : p u₂ - p v ≠ 0 := sub_ne_zero.mpr fun h => hu₂.1 (hp_inj h)
  have hrew : ∀ {a : V} (_ : IsHullEdge p a v) (z : V),
      zcross (p v - p a) (p z - p a) = zcross (p z - p v) (p a - p v) := fun _ _ => by
    simp only [zcross, Complex.sub_re, Complex.sub_im]; ring
  have hz12 : 0 ≤ zcross (p u₁ - p v) (p u₂ - p v) := by
    have := hu₂.2 u₁; rwa [hrew hu₂ u₁] at this
  have hz21 : 0 ≤ zcross (p u₂ - p v) (p u₁ - p v) := by
    have := hu₁.2 u₂; rwa [hrew hu₁ u₂] at this
  rcases zcross_noncollinear_left D hnoncol hu₁.1 hu₁.2 with ⟨z₀, hz₀⟩
  have hflip : ∀ a : V, zcross (p a - p v) (p z₀ - p v) = -zcross (p z₀ - p v) (p a - p v) :=
    fun a => by simp only [zcross]; ring
  rw [hrew hu₁ z₀] at hz₀
  have hz2 := hu₂.2 z₀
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
      | zero => intro _; simpa using heq
      | succ m ih =>
        intro hm
        have heq_m := ih (by omega)
        rw [show i - m = (i - (m + 1)) + 1 by omega,
          show j - m = (j - (m + 1)) + 1 by omega] at heq_m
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
  have hh_pos : 0 < h := (Nat.find_spec hex_rep).1
  have hh_eq : step h = step 0 := (Nat.find_spec hex_rep).2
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

private theorem fin_mk_add_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m, by omega⟩ : Fin (r + 3)) + 1 = ⟨m + 1, hm⟩ :=
  Fin.ext (by
    change (m + (1 : Fin (r + 3)).val) % (r + 3) = m + 1
    rw [Fin.val_one]
    exact Nat.mod_eq_of_lt hm)

private theorem fin_mk_sub_one {r m : ℕ} (hm : m + 1 < r + 3) :
    (⟨m + 1, hm⟩ : Fin (r + 3)) - 1 = ⟨m, by omega⟩ :=
  sub_eq_iff_eq_add.mpr (fin_mk_add_one hm).symm

private theorem exists_hullCycle {V : Type*} [Fintype V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    (hn : 3 ≤ Fintype.card V) :
    ∃ (r : ℕ) (v : Fin (r + 3) → V),
      Function.Injective v ∧
      (∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1))) ∧
      (∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1))) ∧
      (∀ z : V, z ≠ v 0 →
        dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
          (zpos D.pos z - zpos D.pos (v 0)) < Real.pi) ∧
      (∀ k : Fin (r + 3),
        dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
          (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi) := by
  classical
  let p := zpos D.pos
  rcases exists_hullStart D hmax hn with ⟨v₀, v₁, hv01_hull, hv01_adj, hv0_lt⟩
  let nextEdge : V × V → V × V := fun e =>
    if h : IsHullEdge p e.1 e.2 then
      (e.2, Classical.choose (exists_hullNext D hmax hnoncol h))
    else e
  have hnext_spec {e : V × V} (he : IsHullEdge p e.1 e.2) :
      (nextEdge e).1 = e.2 ∧ IsHullEdge p e.2 (nextEdge e).2 ∧ H.Adj e.2 (nextEdge e).2 ∧
        dirAngle (p e.2 - p e.1) (p (nextEdge e).2 - p e.2) < Real.pi := by
    have hch := Classical.choose_spec (exists_hullNext D hmax hnoncol he)
    dsimp only [nextEdge]
    rw [dite_eq_left he]
    exact ⟨rfl, hch.1, hch.2.1, hch.2.2⟩
  let step : ℕ → V × V := Nat.rec (v₀, v₁) (fun _ e => nextEdge e)
  have hstep_inv :
      ∀ k : ℕ, IsHullEdge p (step k).1 (step k).2 ∧ H.Adj (step k).1 (step k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hv01_hull, hv01_adj⟩
    | succ k ih =>
      have hs := hnext_spec ih.1
      change IsHullEdge p (nextEdge (step k)).1 (nextEdge (step k)).2 ∧
        H.Adj (nextEdge (step k)).1 (nextEdge (step k)).2
      rw [hs.1]
      exact ⟨hs.2.1, hs.2.2.1⟩
  have hstep_turn (k : ℕ) : (step (k + 1)).1 = (step k).2 ∧
      dirAngle (p (step k).2 - p (step k).1) (p (step (k + 1)).2 - p (step k).2) < Real.pi :=
    let hs := hnext_spec (hstep_inv k).1
    ⟨hs.1, hs.2.2.2⟩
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
      exact hv01_hull.1 hfst.symm
    · have hs2 : step 2 = step 0 := h2 ▸ hh_eq
      have h12 : (step 1).2 = (step 0).1 := (hstep_turn 1).1.symm.trans (congrArg Prod.fst hs2)
      have hv10 : IsHullEdge p v₁ v₀ := by
        have hinv := (hstep_inv 1).1
        rwa [ht0, h12] at hinv
      rcases zcross_noncollinear_left D hnoncol hv01_hull.1 hv01_hull.2 with ⟨z₀, hz₀⟩
      have heq_neg :
          zcross (p v₀ - p v₁) (p z₀ - p v₁) = -zcross (p v₁ - p v₀) (p z₀ - p v₀) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      linarith only [hz₀, hv10.2 z₀, heq_neg]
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
  refine ⟨r, v, hv_inj, hv_hull, hv_adj, fun z hz => ?_, hv_turn⟩
  have hv1_eq : v 1 = v₁ := (zero_add (1 : Fin (r + 3)) ▸ hv_snd 0).symm
  rw [hv1_eq]
  exact hv0_lt z hz

private theorem hull_lastIdx_add_one (r : ℕ) : (⟨r + 2, by omega⟩ : Fin (r + 3)) + 1 = 0 :=
  Fin.ext (by change (r + 2 + 1) % (r + 3) = 0; simp only [Nat.mod_self])

private theorem hull_v_sub_v0_ne_zero {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} {v : Fin (r + 3) → V} (hv_inj : Function.Injective v)
    (k : Fin (r + 3)) (hk : k.val ≠ 0) :
    v k ≠ v 0 ∧ zpos D.pos (v k) - zpos D.pos (v 0) ≠ 0 := by
  have hne : v k ≠ v 0 := fun h => hk (congrArg Fin.val (hv_inj h))
  exact ⟨hne, sub_ne_zero.mpr fun h => hne (zpos_inj D.inj h)⟩

private theorem zcross_eq_zero_of_dirAngle_eq {d₀ u w : ℂ} (hd0 : d₀ ≠ 0) (hu : u ≠ 0)
    (hw : w ≠ 0) (heq : dirAngle d₀ u = dirAngle d₀ w) (hpi : dirAngle d₀ w ≤ Real.pi) :
    zcross u w = 0 := by
  have h1 := zcross_nonneg_of_dirAngle_le hd0 hu hw heq.le hpi
  have h2 := zcross_nonneg_of_dirAngle_le hd0 hw hu heq.ge (heq ▸ hpi)
  rw [zcross_antisymm] at h2
  linarith only [h1, h2]

private theorem hullCycle_mono {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi) :
    ∀ (a b : ℕ), (_ : a ≤ b) → (hb : b ≤ r + 1) →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos (v ⟨a + 1, by omega⟩) - zpos D.pos (v 0)) ≤
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos (v ⟨b + 1, by omega⟩) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  have hd0 : p (v 1) - p (v 0) ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  have hstep : ∀ (m : ℕ), (hm : m + 1 ≤ r + 1) →
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 1, by omega⟩) - p (v 0)) ≤
      dirAngle (p (v 1) - p (v 0)) (p (v ⟨m + 2, by omega⟩) - p (v 0)) := by
    intro m hm
    let k : Fin (r + 3) := ⟨m + 1, by omega⟩
    let k1 : Fin (r + 3) := ⟨m + 2, by omega⟩
    have hk1 : k + 1 = k1 := Fin.ext (by
      change ((m + 1) + 1) % (r + 3) = m + 2; exact Nat.mod_eq_of_lt (by omega))
    have ⟨hvk_ne, hvk_sub⟩ := hull_v_sub_v0_ne_zero D hv_inj k (by dsimp [k]; omega)
    have ⟨_, hvk1_sub⟩ := hull_v_sub_v0_ne_zero D hv_inj k1 (by dsimp [k1]; omega)
    have hzc : 0 ≤ zcross (p (v k) - p (v 0)) (p (v k1) - p (v 0)) := by
      have := (hv_hull k).2 (v 0)
      rw [hk1, zcross_tri_rot (p (v 0)) (p (v k)) (p (v k1))] at this
      exact this
    exact dirAngle_le_of_zcross_nonneg hd0 hvk_sub hvk1_sub (hv0_lt (v k) hvk_ne) hzc
  intro a b hab hb
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hstep b hb)

private theorem mem_hullFanTri_of_cycle {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (x : V) :
    ∃ j : Fin (r + 1),
      zpos D.pos x ∈ closedTri (zpos D.pos (v 0))
        (zpos D.pos (v ⟨j.val + 1, by omega⟩))
        (zpos D.pos (v ⟨j.val + 2, by omega⟩)) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0 : p (v 1) - p (v 0) ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  by_cases hxv0 : x = v 0
  · subst hxv0
    refine ⟨0, (closedTri_self ?_).1⟩
    have hhv := (hv_hull 1).2 (v 0)
    have h2 : (1 : Fin (r + 3)) + 1 = ⟨2, by omega⟩ := h1_fin ▸ fin_mk_add_one (by omega)
    rw [h2, zcross_tri_rot (p (v 0)) (p (v 1)) (p (v ⟨2, by omega⟩))] at hhv
    simpa only [Fin.val_zero, zero_add, h1_fin] using hhv
  · classical
    let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
    have ⟨_, hlast_sub⟩ := hull_v_sub_v0_ne_zero D hv_inj lastIdx (by dsimp [lastIdx]; omega)
    have hx_sub : p x - p (v 0) ≠ 0 := sub_ne_zero.mpr fun h => hxv0 (hp_inj h)
    have hx_le_last : dirAngle (p (v 1) - p (v 0)) (p x - p (v 0)) ≤
        dirAngle (p (v 1) - p (v 0)) (p (v lastIdx) - p (v 0)) := by
      have hz := (hv_hull lastIdx).2 x
      rw [hull_lastIdx_add_one r, zcross_tri_rot (p x) (p (v lastIdx)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p x) (p (v lastIdx))] at hz
      exact dirAngle_le_of_zcross_nonneg hd0 hx_sub hlast_sub (hv0_lt x hxv0) hz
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
        have hmono := hullCycle_mono D hv_inj hv_hull hv0_lt r (r + 1) (by omega) (by omega)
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
    have ⟨_, hxj1_sub⟩ := hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 1, by omega⟩ (by dsimp; omega)
    have ⟨hxj2_ne, hxj2_sub⟩ :=
      hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 2, by omega⟩ (by dsimp; omega)
    have he1 := zcross_nonneg_of_dirAngle_le hd0 hxj1_sub hx_sub hj_lo (hv0_lt x hxv0).le
    have he3 : 0 ≤ zcross (p (v 0) - p (v ⟨j.val + 2, by omega⟩))
        (p x - p (v ⟨j.val + 2, by omega⟩)) := by
      rw [zcross_tri_rot (p x) (p (v ⟨j.val + 2, by omega⟩)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p x) (p (v ⟨j.val + 2, by omega⟩))]
      exact zcross_nonneg_of_dirAngle_le hd0 hx_sub hxj2_sub hj_hi
        (hv0_lt (v ⟨j.val + 2, by omega⟩) hxj2_ne).le
    have he2 : 0 ≤ zcross (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
        (p x - p (v ⟨j.val + 1, by omega⟩)) := by
      have hz := (hv_hull ⟨j.val + 1, by omega⟩).2 x
      rwa [fin_mk_add_one (by omega)] at hz
    exact ⟨j, he1, he2, he3⟩

private theorem complex_eq_proj_of_zcross_zero {d u : ℂ} (hd : d ≠ 0) (hz : zcross d u = 0) :
    u = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by
  have him : (u / d).im = 0 := by rw [zcross_div hd, hz, zero_div]
  have hre : (u / d).re = zdot d u / ‖d‖ ^ 2 := zdot_div hd
  have hdiv : u / d = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [hre, him, Complex.ofReal_re, Complex.ofReal_im]
  calc u = (u / d) * d := by field_simp [hd]
    _ = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by rw [hdiv]

private theorem hullArc_coord_monotone {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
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
    rw [show p (v (arc i.succ)) - p (v (arc i.castSucc)) =
      (p (v (arc i.succ)) - q₀) - (p (v (arc i.castSucc)) - q₀) by ring, h2, h1]
    dsimp only [t]
    push_cast
    ring
  have hstep_ne (i : Fin m) : t i.succ - t i.castSucc ≠ 0 := fun h0 => by
    have hvec := hstep_diff i
    rw [h0, Complex.ofReal_zero, zero_mul] at hvec
    have hadj : H.Adj (v (arc i.castSucc)) (v (arc i.succ)) := harc_succ i ▸ hv_adj (arc i.castSucc)
    exact hadj.ne (hp_inj (sub_eq_zero.mp hvec)).symm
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
    have ht := hv_turn (arc i0.castSucc)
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
    | zero => intro _; exact mul_self_pos.mpr (hstep_ne ⟨0, hm0⟩)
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

private theorem notMem_between_monotone_collinear_arc {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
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
    (hb_bet :
      min (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2) ≤
        zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ∧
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
    rw [show (⟨(0 : Fin (m + 1)).val, by omega⟩ : Fin (r + 3)) = 0 from Fin.ext rfl, add_zero]
  have hb_bet1 := hb_bet.1
  have hb_bet2 := hb_bet.2
  change min (coord (p (v s0))) (t ⟨m, by omega⟩) ≤ coord (p b) at hb_bet1
  change coord (p b) ≤ max (coord (p (v s0))) (t ⟨m, by omega⟩) at hb_bet2
  rw [← ht0'] at hb_bet1 hb_bet2
  have htb_bounds : t' 0 ≤ tb ∧ tb ≤ t' ⟨m, by omega⟩ := by
    rcases hsgn with rfl | rfl
    · have hle : t 0 ≤ t ⟨m, by omega⟩ := by
        dsimp only [t'] at h0m_lt
        linarith only [h0m_lt]
      rw [min_eq_left hle] at hb_bet1
      rw [max_eq_right hle] at hb_bet2
      dsimp only [t', tb]
      exact ⟨by linarith only [hb_bet1], by linarith only [hb_bet2]⟩
    · have hle : t ⟨m, by omega⟩ ≤ t 0 := by
        dsimp only [t'] at h0m_lt
        linarith only [h0m_lt]
      rw [min_eq_right hle] at hb_bet1
      rw [max_eq_left hle] at hb_bet2
      dsimp only [t', tb]
      exact ⟨by linarith only [hb_bet2], by linarith only [hb_bet1]⟩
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
    have hne : t k'.succ - t k'.castSucc ≠ 0 := fun h0 =>
      hden.ne' (by dsimp only [t']; rw [← mul_sub, h0, mul_zero])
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
    (harc_succ ▸ hv_adj (arc k'.castSucc)) ((zpos_mem_openSegC_iff D.pos _ _ _).mp hb_seg)

private theorem hullArc_notMem {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (s0 : Fin (r + 3)) {m : ℕ} (hm0 : 0 < m) (hm_le : m ≤ r + 2)
    {q₀ d : ℂ} (hd : d ≠ 0)
    (hcol : ∀ i : Fin (m + 1), zcross d (zpos D.pos (v (s0 + ⟨i.val, by omega⟩)) - q₀) = 0)
    {b : V} (hb_col : zcross d (zpos D.pos b - q₀) = 0)
    (hb_not : ∀ i : Fin (m + 1), b ≠ v (s0 + ⟨i.val, by omega⟩))
    (hb_bet :
      min (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2) ≤
        zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ∧
      zdot d (zpos D.pos b - q₀) / ‖d‖ ^ 2 ≤
      max (zdot d (zpos D.pos (v s0) - q₀) / ‖d‖ ^ 2)
          (zdot d (zpos D.pos (v (s0 + ⟨m, by omega⟩)) - q₀) / ‖d‖ ^ 2)) :
    False :=
  let ⟨_, hsgn, hinc⟩ := hullArc_coord_monotone D hv_adj hv_turn s0 hm0 hm_le hd hcol
  notMem_between_monotone_collinear_arc D hv_adj s0 hm0 hm_le hd hcol hsgn hinc hb_col hb_not hb_bet

private theorem pos_scale_of_zcross_zero_of_dirAngle_lt {d u : ℂ} (hd : d ≠ 0) (hu : u ≠ 0)
    (hzc : zcross d u = 0) (hlt : dirAngle d u < Real.pi) :
    ∃ t : ℝ, 0 < t ∧ u = (t : ℂ) * d := by
  let t : ℝ := zdot d u / ‖d‖ ^ 2
  have hu_eq : u = (t : ℂ) * d := complex_eq_proj_of_zcross_zero hd hzc
  have ht_ne : t ≠ 0 := by
    intro h0; apply hu; rw [hu_eq, h0, Complex.ofReal_zero, zero_mul]
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · exfalso
    have hpos : 0 < -t := neg_pos.mpr ht_neg
    have hu_neg : u = ((-t : ℝ) : ℂ) * (-d) := by rw [hu_eq]; push_cast; ring
    have hda : dirAngle d u = dirAngle d (-d) := by
      rw [hu_neg]; exact dirAngle_real_mul hpos
    have hzc_neg : zcross d (-d) = 0 := by
      simp only [zcross, Complex.neg_re, Complex.neg_im]; ring
    have hang : dirAngle d (-d) = InnerProductGeometry.angle d (-d) :=
      dirAngle_eq_angle_of_nonneg hd (neg_ne_zero.mpr hd) (le_of_eq hzc_neg.symm)
    rw [hda, hang, InnerProductGeometry.angle_self_neg_of_ne_zero hd] at hlt
    exact lt_irrefl Real.pi hlt
  · exact ⟨t, ht_pos, hu_eq⟩

private theorem hull_first_last_zcross_pos {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi) :
    0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  have hlast_next : lastIdx + 1 = 0 := hull_lastIdx_add_one r
  have ⟨hlast_ne, hd_last⟩ := hull_v_sub_v0_ne_zero D hv_inj lastIdx (by dsimp [lastIdx]; omega)
  have hd0 : p (v 1) - p (v 0) ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  have hle : 0 ≤ zcross (p (v 1) - p (v 0)) (p (v lastIdx) - p (v 0)) :=
    (hv_hull 0).2 (v lastIdx)
  rcases lt_or_eq_of_le hle with hpos | h0
  · exact hpos
  · exfalso
    rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hd_last h0.symm
        (hv0_lt (v lastIdx) hlast_ne) with ⟨t, ht_pos, ht_eq⟩
    have hcol : ∀ z : V, 0 ≤ -t * zcross (p (v 1) - p (v 0)) (p z - p (v 0)) := by
      intro z
      have hz := (hv_hull lastIdx).2 z
      rw [hlast_next, zcross_tri_rot (p z) (p (v lastIdx)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p z) (p (v lastIdx)), ht_eq,
        zcross_real_mul_right, zcross_antisymm] at hz
      linarith only [hz]
    rcases zcross_noncollinear_left D hnoncol (hv_hull 0).1 (hv_hull 0).2 with ⟨w, hw⟩
    have hneg := hcol w
    have hpos_m : 0 < t * zcross (p (v 1) - p (v 0)) (p w - p (v 0)) := by
      dsimp only [p]; rw [← zero_add (1 : Fin (r + 3))]; exact mul_pos ht_pos hw
    dsimp only [p] at hneg hpos_m
    linarith only [hneg, hpos_m]

private theorem hull_line0_notMem {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hb_col : zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos b - zpos D.pos (v 0)) = 0) :
    False := by
  classical
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0 : d₀ ≠ 0 := (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  have hpb := complex_eq_proj_of_zcross_zero hd0 hb_col
  let tb : ℝ := zdot d₀ (p b - p (v 0)) / ‖d₀‖ ^ 2
  have htb_nonneg : 0 ≤ tb := by
    have hz := (hv_hull lastIdx).2 b
    rw [hull_lastIdx_add_one r, zcross_tri_rot (p b) (p (v lastIdx)) (p (v 0)),
      zcross_tri_rot (p (v 0)) (p b) (p (v lastIdx)), hpb, zcross_real_mul_left] at hz
    exact nonneg_of_mul_nonneg_left hz hlast_pos
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun i =>
    dirAngle d₀ (p (v ⟨i.val + 1, by omega⟩) - p (v 0)) = 0
  have h0S : (0 : Fin (r + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change dirAngle d₀ (p (v ⟨1, by omega⟩) - p (v 0)) = 0
    rw [h1_fin]
    exact dirAngle_self hd0⟩
  let m₀Idx : Fin (r + 1) := S.max' ⟨0, h0S⟩
  let m₀ : ℕ := m₀Idx.val
  have hm₀_le : m₀ ≤ r := Nat.lt_succ_iff.mp m₀Idx.isLt
  have hm₀_da : dirAngle d₀ (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) = 0 :=
    (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
  have hnext_pos : 0 < zcross d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) := by
    rcases eq_or_lt_of_le hm₀_le with hm₀_eq | hm₀_lt
    · exact (show (⟨m₀ + 2, by omega⟩ : Fin (r + 3)) = lastIdx from
        Fin.ext (by dsimp [lastIdx]; omega)) ▸ hlast_pos
    · have hnot : (⟨m₀ + 1, by omega⟩ : Fin (r + 1)) ∉ S := fun h =>
        (by omega : ¬ m₀ + 1 ≤ m₀) (S.le_max' ⟨m₀ + 1, by omega⟩ h)
      have hda_ne : dirAngle d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) ≠ 0 := fun heq => hnot <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      have hle : 0 ≤ zcross d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) := by
        have hz := (hv_hull 0).2 (v ⟨m₀ + 2, by omega⟩)
        rwa [zero_add] at hz
      rcases lt_or_eq_of_le hle with hpos | h0
      · exact hpos
      · exfalso
        have ⟨hne0, hne⟩ := hull_v_sub_v0_ne_zero D hv_inj ⟨m₀ + 2, by omega⟩ (by dsimp; omega)
        rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hne h0.symm
            (hv0_lt (v ⟨m₀ + 2, by omega⟩) hne0) with ⟨t, ht_pos, ht_eq⟩
        exact hda_ne (by rw [ht_eq, dirAngle_real_mul ht_pos, dirAngle_self hd0])
  have hm₀_zc : zcross d₀ (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) = 0 :=
    zcross_eq_zero_of_dirAngle_eq hd0 hd0
      (hull_v_sub_v0_ne_zero D hv_inj ⟨m₀ + 1, by omega⟩ (by dsimp; omega)).2
      (by rw [dirAngle_self hd0, hm₀_da]) (hm₀_da.symm ▸ Real.pi_pos.le)
  let tEnd : ℝ := zdot d₀ (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) / ‖d₀‖ ^ 2
  have hpEnd : p (v ⟨m₀ + 1, by omega⟩) - p (v 0) = (tEnd : ℂ) * d₀ :=
    complex_eq_proj_of_zcross_zero hd0 hm₀_zc
  have htb_le : tb ≤ tEnd := by
    have hz := (hv_hull ⟨m₀ + 1, by omega⟩).2 b
    rw [fin_mk_add_one (by omega)] at hz
    have hid : zcross (p (v ⟨m₀ + 2, by omega⟩) - p (v ⟨m₀ + 1, by omega⟩))
        (p b - p (v ⟨m₀ + 1, by omega⟩)) =
        (tEnd - tb) * zcross d₀ (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) := by
      have hs1 : p (v ⟨m₀ + 2, by omega⟩) - p (v ⟨m₀ + 1, by omega⟩) =
          (p (v ⟨m₀ + 2, by omega⟩) - p (v 0)) - (tEnd : ℂ) * d₀ := by
        rw [← hpEnd]
        ring
      have hs2 : p b - p (v ⟨m₀ + 1, by omega⟩) = ((tb - tEnd : ℝ) : ℂ) * d₀ := by
        rw [show p b - p (v ⟨m₀ + 1, by omega⟩) = (p b - p (v 0)) -
          (p (v ⟨m₀ + 1, by omega⟩) - p (v 0)) by ring, hpb, hpEnd]
        dsimp only [tb]
        push_cast
        ring
      rw [hs1, hs2]
      simp only [zcross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hid] at hz
    linarith only [nonneg_of_mul_nonneg_left hz hnext_pos]
  have hcol_arc : ∀ i : Fin ((m₀ + 1) + 1),
      zcross d₀ (p (v (0 + ⟨i.val, by omega⟩)) - p (v 0)) = 0 := by
    intro i
    rw [zero_add]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [show (⟨i.val, by omega⟩ : Fin (r + 3)) = 0 from Fin.ext hi0, sub_self, zcross_zero_right]
    · have hmo := hullCycle_mono D hv_inj hv_hull hv0_lt (i.val - 1) m₀ (by omega) (by omega)
      rw [show (⟨(i.val - 1) + 1, by omega⟩ : Fin (r + 3)) = ⟨i.val, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hmo
      have hda_i : dirAngle d₀ (p (v ⟨i.val, by omega⟩) - p (v 0)) = 0 :=
        le_antisymm (hm₀_da ▸ hmo) (dirAngle_mem_Ico _ _).1
      exact zcross_eq_zero_of_dirAngle_eq hd0 hd0
        (hull_v_sub_v0_ne_zero D hv_inj ⟨i.val, by omega⟩ (by dsimp; omega)).2
        (by rw [dirAngle_self hd0, hda_i]) (hda_i.symm ▸ Real.pi_pos.le)
  have hm_bet : min (zdot d₀ (p (v 0) - p (v 0)) / ‖d₀‖ ^ 2)
        (zdot d₀ (p (v (0 + ⟨m₀ + 1, by omega⟩)) - p (v 0)) / ‖d₀‖ ^ 2) ≤ tb ∧
      tb ≤ max (zdot d₀ (p (v 0) - p (v 0)) / ‖d₀‖ ^ 2)
        (zdot d₀ (p (v (0 + ⟨m₀ + 1, by omega⟩)) - p (v 0)) / ‖d₀‖ ^ 2) := by
    rw [sub_self, zero_add, show zdot d₀ 0 / ‖d₀‖ ^ 2 = 0 by
      simp only [zdot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, zero_div]]
    exact ⟨le_trans (min_le_left 0 tEnd) htb_nonneg, le_trans htb_le (le_max_right 0 tEnd)⟩
  exact hullArc_notMem D hv_adj hv_turn 0 (m := m₀ + 1) (by omega) (by omega) hd0
    hcol_arc hb_col (fun i => hb_not _) hm_bet

private theorem hull_lineLast_notMem {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hb_col : zcross (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos b - zpos D.pos (v 0)) = 0) :
    False := by
  classical
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  let dLast := p (v lastIdx) - p (v 0)
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have ⟨hlast_ne, hdLast⟩ := hull_v_sub_v0_ne_zero D hv_inj lastIdx (by dsimp [lastIdx]; omega)
  have hd0 : d₀ ≠ 0 := (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  let tb : ℝ := zdot dLast (p b - p (v 0)) / ‖dLast‖ ^ 2
  have hpb : p b - p (v 0) = (tb : ℂ) * dLast := complex_eq_proj_of_zcross_zero hdLast hb_col
  have htb_nonneg : 0 ≤ tb := by
    have hz : 0 ≤ zcross d₀ (p b - p (v 0)) := by simpa only [zero_add] using (hv_hull 0).2 b
    rw [hpb, zcross_real_mul_right] at hz
    exact nonneg_of_mul_nonneg_left hz hlast_pos
  let θ_last := dirAngle d₀ dLast
  have hpi_last : θ_last ≤ Real.pi := (hv0_lt (v lastIdx) hlast_ne).le
  let S : Finset (Fin (r + 2)) := Finset.univ.filter fun i =>
    dirAngle d₀ (p (v ⟨i.val + 1, by omega⟩) - p (v 0)) = θ_last
  have hrS : (⟨r + 1, by omega⟩ : Fin (r + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let m₁Idx : Fin (r + 2) := S.min' ⟨⟨r + 1, by omega⟩, hrS⟩
  let m₁ : ℕ := m₁Idx.val
  have hm₁_da : dirAngle d₀ (p (v ⟨m₁ + 1, by omega⟩) - p (v 0)) = θ_last :=
    (Finset.mem_filter.mp (S.min'_mem ⟨⟨r + 1, by omega⟩, hrS⟩)).2
  have hm₁_pos : 0 < m₁ := by_contra fun hm0 =>
    hlast_pos.ne' (zcross_eq_zero_of_dirAngle_eq hd0 hd0 hdLast
      ((show (⟨m₁ + 1, by omega⟩ : Fin (r + 3)) = 1 from
        (Fin.ext (by dsimp only; omega)).trans h1_fin) ▸ hm₁_da) hpi_last)
  have hprev_pos : 0 < zcross (p (v ⟨m₁, by omega⟩) - p (v 0)) dLast := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm₁_pos) with h1 | h2
    · exact ((Fin.ext h1.symm : (⟨m₁, by omega⟩ : Fin (r + 3)) = ⟨1, by omega⟩).trans h1_fin) ▸
        hlast_pos
    · have hnot : (⟨m₁ - 1, by omega⟩ : Fin (r + 2)) ∉ S := fun h =>
        (by omega : ¬ m₁ ≤ m₁ - 1) (S.min'_le ⟨m₁ - 1, by omega⟩ h)
      have hf : (⟨(m₁ - 1) + 1, by omega⟩ : Fin (r + 3)) = ⟨m₁, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hm₁_pos)
      have hda_ne : dirAngle d₀ (p (v ⟨m₁, by omega⟩) - p (v 0)) ≠ θ_last := fun heq => hnot <|
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.symm ▸ heq⟩
      have hle := hf ▸ hullCycle_mono D hv_inj hv_hull hv0_lt (m₁ - 1) (r + 1) (by omega) (by omega)
      exact zcross_pos_of_dirAngle_lt hd0
        (hull_v_sub_v0_ne_zero D hv_inj ⟨m₁, by omega⟩ (by dsimp; omega)).2 hdLast
        (lt_of_le_of_ne hle hda_ne) (by linarith only [hv0_lt (v lastIdx) hlast_ne,
          (dirAngle_mem_Ico d₀ (p (v ⟨m₁, by omega⟩) - p (v 0))).1])
  have hm₁_zc := zcross_eq_zero_of_dirAngle_eq hd0 hdLast
    (hull_v_sub_v0_ne_zero D hv_inj ⟨m₁ + 1, by omega⟩ (by dsimp; omega)).2
    hm₁_da.symm (hm₁_da.symm ▸ hpi_last)
  let tStart : ℝ := zdot dLast (p (v ⟨m₁ + 1, by omega⟩) - p (v 0)) / ‖dLast‖ ^ 2
  have hpStart : p (v ⟨m₁ + 1, by omega⟩) - p (v 0) = (tStart : ℂ) * dLast :=
    complex_eq_proj_of_zcross_zero hdLast hm₁_zc
  have htb_le : tb ≤ tStart := by
    have hz := (hv_hull ⟨m₁, by omega⟩).2 b
    rw [fin_mk_add_one (by omega)] at hz
    have hid : zcross (p (v ⟨m₁ + 1, by omega⟩) - p (v ⟨m₁, by omega⟩))
        (p b - p (v ⟨m₁, by omega⟩)) =
        (tStart - tb) * zcross (p (v ⟨m₁, by omega⟩) - p (v 0)) dLast := by
      rw [show p (v ⟨m₁ + 1, by omega⟩) - p (v ⟨m₁, by omega⟩) =
            (tStart : ℂ) * dLast - (p (v ⟨m₁, by omega⟩) - p (v 0)) by rw [← hpStart]; ring,
        show p b - p (v ⟨m₁, by omega⟩) =
            (tb : ℂ) * dLast - (p (v ⟨m₁, by omega⟩) - p (v 0)) by rw [← hpb]; ring]
      simp only [zcross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rw [hid] at hz
    linarith only [nonneg_of_mul_nonneg_left hz hprev_pos]
  let s0 : Fin (r + 3) := ⟨m₁ + 1, by omega⟩
  let m : ℕ := r + 2 - m₁
  have hm_eq : s0 + ⟨m, by omega⟩ = 0 := Fin.ext (by
    change (m₁ + 1 + m) % (r + 3) = 0
    rw [show m₁ + 1 + m = r + 3 by dsimp only [m]; omega, Nat.mod_self])
  have hcol_arc : ∀ i : Fin (m + 1),
      zcross dLast (p (v (s0 + ⟨i.val, by omega⟩)) - p (v 0)) = 0 := by
    intro i
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with him | hilt
    · rw [(Fin.ext him : (⟨i.val, by omega⟩ : Fin (r + 3)) = ⟨m, by omega⟩),
        hm_eq, sub_self, zcross_zero_right]
    · have hi_idx : s0 + ⟨i.val, by omega⟩ = ⟨(m₁ + i.val) + 1, by omega⟩ := Fin.ext (by
        change (m₁ + 1 + i.val) % (r + 3) = (m₁ + i.val) + 1
        rw [Nat.mod_eq_of_lt (by omega)]
        ring)
      rw [hi_idx]
      have hmo1 := hullCycle_mono D hv_inj hv_hull hv0_lt m₁ (m₁ + i.val) (by omega) (by omega)
      have hmo2 := hullCycle_mono D hv_inj hv_hull hv0_lt (m₁ + i.val) (r + 1) (by omega) (by omega)
      have hda_eq : dirAngle d₀ (p (v ⟨m₁ + i.val + 1, by omega⟩) - p (v 0)) = θ_last :=
        le_antisymm hmo2 (hm₁_da ▸ hmo1)
      exact zcross_eq_zero_of_dirAngle_eq hd0 hdLast
        (hull_v_sub_v0_ne_zero D hv_inj ⟨m₁ + i.val + 1, by omega⟩ (by dsimp; omega)).2
        hda_eq.symm (hda_eq.symm ▸ hpi_last)
  have hm_bet : min tStart (zdot dLast (p (v (s0 + ⟨m, by omega⟩)) - p (v 0)) / ‖dLast‖ ^ 2) ≤ tb ∧
      tb ≤ max tStart (zdot dLast (p (v (s0 + ⟨m, by omega⟩)) - p (v 0)) / ‖dLast‖ ^ 2) := by
    rw [hm_eq, sub_self, show zdot dLast 0 / ‖dLast‖ ^ 2 = 0 by
      simp only [zdot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero, zero_div]]
    exact ⟨le_trans (min_le_right tStart 0) htb_nonneg, le_trans htb_le (le_max_left tStart 0)⟩
  exact hullArc_notMem D hv_adj hv_turn s0 (by omega) (by omega) hdLast hcol_arc hb_col
    (fun i => hb_not _) hm_bet

private theorem hullSeg_from_v0_notMem {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b a : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    (hba_hull : IsHullEdge (zpos D.pos) b a)
    {k : Fin (r + 3)} (hk1 : 1 ≤ k.val)
    (hb_seg : zpos D.pos b ∈ openSegC (zpos D.pos (v 0)) (zpos D.pos (v k)))
    (hL0 : zcross (zpos D.pos a - zpos D.pos b) (zpos D.pos (v 0) - zpos D.pos b) = 0)
    (hLk : zcross (zpos D.pos a - zpos D.pos b) (zpos D.pos (v k) - zpos D.pos b) = 0) :
    False := by
  let p := zpos D.pos
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  rcases (mem_openSegC_iff).mp hb_seg with ⟨t, ht0, ht1, hpb_eq⟩
  let dw := p (v k) - p (v 0)
  have hdw : dw ≠ 0 := (hull_v_sub_v0_ne_zero D hv_inj k (by omega)).2
  have hpb_sub : p b - p (v 0) = (t : ℂ) * dw := by dsimp only [p, dw]; rw [hpb_eq]; push_cast; ring
  have hwk_b : p (v k) - p b = ((1 - t : ℝ) : ℂ) * dw := by
    dsimp only [p, dw]; rw [hpb_eq]; push_cast; ring
  have hzc_ba_dw : zcross (p a - p b) dw = 0 := by
    have hmul : zcross (p a - p b) (p (v k) - p b) = (1 - t) * zcross (p a - p b) dw := by
      rw [hwk_b, zcross_real_mul_right]
    rw [hLk] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left (sub_pos.mpr ht1).ne'
  let s : ℝ := zdot dw (p a - p b) / ‖dw‖ ^ 2
  have hzc_dw_ba : zcross dw (p a - p b) = 0 := by rw [zcross_antisymm, hzc_ba_dw, neg_zero]
  have hpa_sub : p a - p b = (s : ℂ) * dw := complex_eq_proj_of_zcross_zero hdw hzc_dw_ba
  have hs_ne : s ≠ 0 := fun hs0 => hba_hull.1 <| zpos_inj D.inj <|
    (sub_eq_zero.mp (by rw [hpa_sub, hs0, Complex.ofReal_zero, zero_mul] : p a - p b = 0)).symm
  have _ := hL0
  have hba_zcross : ∀ z : V, 0 ≤ s * zcross dw (p z - p (v 0)) := fun z => by
    have hz := hba_hull.2 z
    have hid : zcross (p a - p b) (p z - p b) = s * zcross dw (p z - p (v 0)) := by
      rw [show p z - p b = (p z - p (v 0)) - (t : ℂ) * dw by rw [← hpb_sub]; ring, hpa_sub]
      simp only [zcross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rwa [hid] at hz
  rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
  · have hright : ∀ z : V, zcross dw (p z - p (v 0)) ≤ 0 := fun z =>
      nonpos_of_mul_nonneg_right (hba_zcross z) hs_neg
    have hzc_last : zcross (p (v lastIdx) - p (v 0)) (p b - p (v 0)) = 0 := by
      have h2 := (hv_hull lastIdx).2 (v k)
      rw [hull_lastIdx_add_one r, zcross_tri_rot (p (v k)) (p (v lastIdx)) (p (v 0)),
        zcross_tri_rot (p (v 0)) (p (v k)) (p (v lastIdx))] at h2
      have hzc0 : zcross dw (p (v lastIdx) - p (v 0)) = 0 := le_antisymm (hright (v lastIdx)) h2
      rw [hpb_sub, zcross_real_mul_right, zcross_antisymm, hzc0, neg_zero, mul_zero]
    exact hull_lineLast_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not hzc_last
  · have hleft : ∀ z : V, 0 ≤ zcross dw (p z - p (v 0)) := fun z =>
      nonneg_of_mul_nonneg_right (hba_zcross z) hs_pos
    have hzc_0 : zcross (p (v 1) - p (v 0)) (p b - p (v 0)) = 0 := by
      have h1 := hleft (v 1)
      have h2 := (hv_hull 0).2 (v k)
      rw [zero_add] at h2
      rw [zcross_antisymm] at h1
      have hzc0 : zcross (p (v 1) - p (v 0)) dw = 0 := by
        dsimp only [dw] at h1 ⊢; linarith only [h1, h2]
      rw [hpb_sub, zcross_real_mul_right, hzc0, mul_zero]
    exact hull_line0_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not hzc_0

private theorem hullEdge_notMem_nondeg_fanTri {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b a : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k) (hba_hull : IsHullEdge (zpos D.pos) b a)
    {j : Fin (r + 1)}
    (hb_tri : zpos D.pos b ∈ closedTri (zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 1, by omega⟩)) (zpos D.pos (v ⟨j.val + 2, by omega⟩)))
    (hΔ_pos : 0 < zcross (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) :
    False := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let k₁ : Fin (r + 3) := ⟨j.val + 1, by omega⟩
  let k₂ : Fin (r + 3) := ⟨j.val + 2, by omega⟩
  let x₁ := v k₁
  let x₂ := v k₂
  rcases (mem_closedTri_iff_bary hΔ_pos).mp hb_tri with ⟨hα0, hβ0, hγ0⟩
  let α := baryA (p (v 0)) (p x₁) (p x₂) (p b)
  let β := baryB (p (v 0)) (p x₁) (p x₂) (p b)
  let γ := baryC (p (v 0)) (p x₁) (p x₂) (p b)
  have hsum1 : α + β + γ = 1 := by
    dsimp only [α, β, γ, baryA]
    ring
  let L : V → ℝ := fun z => zcross (p a - p b) (p z - p b)
  have hL_combo : α * L (v 0) + β * L x₁ + γ * L x₂ = 0 := by
    have hsum0 : (α : ℂ) * (p (v 0) - p b) + (β : ℂ) * (p x₁ - p b) +
        (γ : ℂ) * (p x₂ - p b) = 0 := by
      have h1 : (α : ℂ) * p (v 0) + (β : ℂ) * p x₁ + (γ : ℂ) * p x₂ -
          ((α : ℂ) + (β : ℂ) + (γ : ℂ)) * p b = 0 := by
        rw [← bary_repr hΔ_pos.ne' (p b), ← Complex.ofReal_add, ← Complex.ofReal_add, hsum1,
          Complex.ofReal_one, one_mul, sub_self]
      linear_combination h1
    have hzc0 := congrArg (zcross (p a - p b)) hsum0
    have hlin : zcross (p a - p b) ((α : ℂ) * (p (v 0) - p b) +
        (β : ℂ) * (p x₁ - p b) + (γ : ℂ) * (p x₂ - p b)) =
        α * L (v 0) + β * L x₁ + γ * L x₂ := by
      dsimp only [L]
      simp only [zcross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    rwa [hlin, zcross_zero_right] at hzc0
  have hαL0 := mul_nonneg hα0 (hba_hull.2 (v 0))
  have hβL0 := mul_nonneg hβ0 (hba_hull.2 x₁)
  have hγL0 := mul_nonneg hγ0 (hba_hull.2 x₂)
  have hαL : α * L (v 0) = 0 := by linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hβL : β * L x₁ = 0 := by linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hγL : γ * L x₂ = 0 := by linarith only [hL_combo, hαL0, hβL0, hγL0]
  have hα_lt1 : α < 1 := by_contra fun h1 => hb_not 0 (hp_inj (bary_eq_a hΔ_pos.ne'
    (by linarith only [h1, hsum1, hβ0, hγ0]) (by linarith only [h1, hsum1, hβ0, hγ0])))
  have hβ_lt1 : β < 1 := by_contra fun h1 => hb_not k₁ (hp_inj (bary_eq_b hΔ_pos.ne'
    (by linarith only [h1, hsum1, hα0, hγ0]) (by linarith only [h1, hsum1, hα0, hγ0])))
  have hγ_lt1 : γ < 1 := by_contra fun h1 => hb_not k₂ (hp_inj (bary_eq_c hΔ_pos.ne'
    (by linarith only [h1, hsum1, hα0, hβ0]) (by linarith only [h1, hsum1, hα0, hβ0])))
  rcases eq_or_lt_of_le hα0 with hαz | hαp
  · have hx2_eq : v (k₁ + 1) = x₂ := congrArg v (fin_mk_add_one (by omega))
    have hadj12 : H.Adj x₁ x₂ := hx2_eq ▸ hv_adj k₁
    exact zpos_notMem_openSegC_of_adj D hadj12 b (mem_openSegC_bc_of_bary_pos hΔ_pos hαz.symm
      (by linarith only [hsum1, hαz, hγ_lt1]) (by linarith only [hsum1, hαz, hβ_lt1]))
  · rcases eq_or_lt_of_le hγ0 with hγz | hγp
    · have hβp : 0 < β := by linarith only [hsum1, hγz, hα_lt1]
      exact hullSeg_from_v0_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not hba_hull
        (k := k₁) (by dsimp [k₁]; omega) (mem_openSegC_ab_of_bary_pos hΔ_pos hγz.symm hαp hβp)
        ((mul_eq_zero.mp hαL).resolve_left hαp.ne') ((mul_eq_zero.mp hβL).resolve_left hβp.ne')
    · rcases eq_or_lt_of_le hβ0 with hβz | hβp
      · exact hullSeg_from_v0_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not
          hba_hull (k := k₂) (by dsimp [k₂]; omega)
          (mem_openSegC_ac_of_bary_pos hΔ_pos hβz.symm hαp hγp)
          ((mul_eq_zero.mp hαL).resolve_left hαp.ne') ((mul_eq_zero.mp hγL).resolve_left hγp.ne')
      · have hba_ne : p a - p b ≠ 0 := sub_ne_zero.mpr fun h => hba_hull.1 (hp_inj h).symm
        have hcol : zcross (p x₁ - p (v 0)) (p x₂ - p (v 0)) = 0 := by
          rw [show p x₁ - p (v 0) = (p x₁ - p b) - (p (v 0) - p b) by ring,
            show p x₂ - p (v 0) = (p x₂ - p b) - (p (v 0) - p b) by ring,
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hβL).resolve_left hβp.ne'),
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hαL).resolve_left hαp.ne'),
            complex_eq_proj_of_zcross_zero hba_ne ((mul_eq_zero.mp hγL).resolve_left hγp.ne')]
          simp only [zcross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        linarith only [hΔ_pos, hcol]

private theorem hullEdge_notMem_deg_fanTri {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (hlast_pos : 0 < zcross (zpos D.pos (v 1) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨r + 2, by omega⟩) - zpos D.pos (v 0)))
    {b : V} (hb_not : ∀ k : Fin (r + 3), b ≠ v k)
    {j : Fin (r + 1)}
    (hb_tri : zpos D.pos b ∈ closedTri (zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 1, by omega⟩)) (zpos D.pos (v ⟨j.val + 2, by omega⟩)))
    (hΔ_zero : 0 = zcross (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
      (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) :
    False := by
  let p := zpos D.pos
  let d₀ := p (v 1) - p (v 0)
  let lastIdx : Fin (r + 3) := ⟨r + 2, by omega⟩
  let dLast := p (v lastIdx) - p (v 0)
  let k₁ : Fin (r + 3) := ⟨j.val + 1, by omega⟩
  let k₂ : Fin (r + 3) := ⟨j.val + 2, by omega⟩
  let x₁ := v k₁
  let x₂ := v k₂
  have hd0 : d₀ ≠ 0 := (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  have ⟨hx1_ne, hu1⟩ := hull_v_sub_v0_ne_zero D hv_inj k₁ (by dsimp [k₁]; omega)
  have ⟨hx2_ne, hu2⟩ := hull_v_sub_v0_ne_zero D hv_inj k₂ (by dsimp [k₂]; omega)
  have hmo12 := hullCycle_mono D hv_inj hv_hull hv0_lt j.val (j.val + 1) (by omega) (by omega)
  have hx1_nonneg : 0 ≤ dirAngle d₀ (p x₁ - p (v 0)) := (dirAngle_mem_Ico _ _).1
  have hda_eq : dirAngle d₀ (p x₁ - p (v 0)) = dirAngle d₀ (p x₂ - p (v 0)) :=
    (eq_or_lt_of_le hmo12).resolve_right fun hlt => by
      have hdiff : dirAngle d₀ (p x₂ - p (v 0)) - dirAngle d₀ (p x₁ - p (v 0)) < Real.pi := by
        linarith only [hx1_nonneg, hv0_lt x₂ hx2_ne]
      linarith only [hΔ_zero, zcross_pos_of_dirAngle_lt hd0 hu1 hu2 hlt hdiff]
  have hb_zc_of_pos_scales {d : ℂ} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
      (hr1_eq : p x₁ - p (v 0) = (r1 : ℂ) * d) (hr2_eq : p x₂ - p (v 0) = (r2 : ℂ) * d) :
      zcross d (p b - p (v 0)) = 0 := by
    have h1 : 0 ≤ r1 * zcross d (p b - p (v 0)) := by
      have h := hb_tri.1
      rwa [hr1_eq, zcross_real_mul_left] at h
    have h2 : 0 ≤ -r2 * zcross d (p b - p (v 0)) := by
      have h := hb_tri.2.2
      rw [zcross_sub_swap (p (v 0)) (p x₂) (p b), hr2_eq, zcross_real_mul_left] at h
      linarith only [h]
    exact le_antisymm (nonpos_of_mul_nonneg_right (by linarith only [h2]) (neg_lt_zero.mpr hr2))
      (nonneg_of_mul_nonneg_right h1 hr1)
  rcases eq_or_lt_of_le hx1_nonneg with hx1_0 | hx1_pos
  · have hx1_zc := zcross_eq_zero_of_dirAngle_eq hd0 hd0 hu1 (by rw [dirAngle_self hd0, hx1_0])
      (hx1_0 ▸ Real.pi_pos.le)
    have hx2_zc := zcross_eq_zero_of_dirAngle_eq hd0 hd0 hu2
      (by rw [dirAngle_self hd0, ← hda_eq, hx1_0]) (hda_eq ▸ hx1_0 ▸ Real.pi_pos.le)
    rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hu1 hx1_zc (hv0_lt x₁ hx1_ne) with
      ⟨r1, hr1, h1⟩
    rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hu2 hx2_zc (hv0_lt x₂ hx2_ne) with
      ⟨r2, hr2, h2⟩
    exact hull_line0_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not
      (hb_zc_of_pos_scales hr1 hr2 h1 h2)
  · have h1_pos : 0 < zcross d₀ (p x₁ - p (v 0)) :=
      zcross_pos_of_dirAngle_lt hd0 hd0 hu1 (dirAngle_self hd0 ▸ hx1_pos)
        (by rw [dirAngle_self hd0, sub_zero]; exact hv0_lt x₁ hx1_ne)
    have h2_pos : 0 < zcross d₀ (p x₂ - p (v 0)) :=
      zcross_pos_of_dirAngle_lt hd0 hd0 hu2 (dirAngle_self hd0 ▸ (hda_eq ▸ hx1_pos))
        (by rw [dirAngle_self hd0, sub_zero]; exact hv0_lt x₂ hx2_ne)
    have ⟨hlast_ne, hdLast⟩ := hull_v_sub_v0_ne_zero D hv_inj lastIdx (by dsimp [lastIdx]; omega)
    have hx2_le_last :=
      hullCycle_mono D hv_inj hv_hull hv0_lt (j.val + 1) (r + 1) (by omega) (by omega)
    rcases eq_or_lt_of_le hx2_le_last with hx2_last | hx2_lt_last
    · have hpi : dirAngle d₀ dLast ≤ Real.pi := (hv0_lt (v lastIdx) hlast_ne).le
      have hr1_eq := complex_eq_proj_of_zcross_zero hdLast
        (zcross_eq_zero_of_dirAngle_eq hd0 hdLast hu1 (hda_eq.trans hx2_last).symm
          ((hda_eq.trans hx2_last).symm ▸ hpi))
      have hr2_eq := complex_eq_proj_of_zcross_zero hdLast
        (zcross_eq_zero_of_dirAngle_eq hd0 hdLast hu2 hx2_last.symm (hx2_last.symm ▸ hpi))
      have hpos_of_eq {x : V} {r_x : ℝ} (hpos : 0 < zcross d₀ (p x - p (v 0)))
          (heq : p x - p (v 0) = (r_x : ℂ) * dLast) : 0 < r_x :=
        pos_of_mul_pos_left ((by rw [heq, zcross_real_mul_right] : zcross d₀ (p x - p (v 0)) = _) ▸
          hpos) hlast_pos.le
      exact hull_lineLast_notMem D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos hb_not
        (hb_zc_of_pos_scales (hpos_of_eq h1_pos hr1_eq) (hpos_of_eq h2_pos hr2_eq) hr1_eq hr2_eq)
    · let t := zdot (p x₁ - p (v 0)) (p x₂ - p (v 0)) / ‖p x₁ - p (v 0)‖ ^ 2
      have ht_eq : p x₂ - p (v 0) = (t : ℂ) * (p x₁ - p (v 0)) :=
        complex_eq_proj_of_zcross_zero hu1 hΔ_zero.symm
      have ht_ne1 : t ≠ 1 := fun h1 => by
        rw [h1, Complex.ofReal_one, one_mul] at ht_eq
        have := congrArg Fin.val (hv_inj (zpos_inj D.inj (sub_left_injective ht_eq.symm)))
        dsimp only [k₁, k₂] at this
        omega
      have h1_last : 0 < zcross (p x₁ - p (v 0)) dLast :=
        zcross_pos_of_dirAngle_lt hd0 hu1 hdLast (hda_eq ▸ hx2_lt_last)
          (by linarith only [hx1_pos, hv0_lt (v lastIdx) hlast_ne])
      have hx2_eq : v (k₁ + 1) = x₂ := congrArg v (fin_mk_add_one (by omega))
      have hz1 : 0 ≤ zcross (p x₂ - p x₁) (p (v 1) - p x₁) := hx2_eq ▸ (hv_hull k₁).2 (v 1)
      have hzL : 0 ≤ zcross (p x₂ - p x₁) (p (v lastIdx) - p x₁) :=
        hx2_eq ▸ (hv_hull k₁).2 (v lastIdx)
      have ht_sub_eq : p x₂ - p x₁ = ((t - 1 : ℝ) : ℂ) * (p x₁ - p (v 0)) := by
        rw [show p x₂ - p x₁ = (p x₂ - p (v 0)) - (p x₁ - p (v 0)) by ring, ht_eq]
        push_cast
        ring
      have hzc_id (q : ℂ) : zcross (p x₂ - p x₁) (q - p x₁) =
          (t - 1) * zcross (p x₁ - p (v 0)) (q - p (v 0)) := by
        rw [ht_sub_eq, show q - p x₁ = (q - p (v 0)) - (p x₁ - p (v 0)) by ring]
        simp only [zcross, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
        ring
      rw [hzc_id, zcross_antisymm (p (v 1) - p (v 0)) (p x₁ - p (v 0))] at hz1
      rw [hzc_id] at hzL
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr ht_ne1) with hlt1 | hgt1
      · exact (mul_neg_of_neg_of_pos hlt1 h1_last).not_ge hzL
      · exact (mul_neg_of_pos_of_neg hgt1 (neg_lt_zero.mpr h1_pos)).not_ge hz1

private theorem hullEdge_eq_of_isHullEdge {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    {b a : V} (hba_hull : IsHullEdge (zpos D.pos) b a) (hba_adj : H.Adj b a) :
    ∃ k : Fin (r + 3), b = v k ∧ a = v (k + 1) := by
  classical
  by_cases hmem : ∃ k : Fin (r + 3), b = v k
  · rcases hmem with ⟨k, rfl⟩
    exact ⟨k, rfl, adj_eq_of_isHullEdge_eq_fst D hnoncol hba_hull (hv_hull k) hba_adj (hv_adj k)⟩
  · exfalso
    have hb_not : ∀ k : Fin (r + 3), b ≠ v k := fun k h => hmem ⟨k, h⟩
    have hlast_pos := hull_first_last_zcross_pos D hnoncol hv_inj hv_hull hv0_lt
    rcases mem_hullFanTri_of_cycle D hv_inj hv_hull hv0_lt b with ⟨j, hb_tri⟩
    have hd0 := (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
    have ⟨_, hu1⟩ := hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 1, by omega⟩ (by dsimp; omega)
    have ⟨hx2_ne, hu2⟩ := hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 2, by omega⟩ (by dsimp; omega)
    have hΔ_nonneg := zcross_nonneg_of_dirAngle_le hd0 hu1 hu2
      (hullCycle_mono D hv_inj hv_hull hv0_lt j.val (j.val + 1) (by omega) (by omega))
      (hv0_lt _ hx2_ne).le
    rcases lt_or_eq_of_le hΔ_nonneg with hΔ_pos | hΔ_zero
    · exact hullEdge_notMem_nondeg_fanTri D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos
        hb_not hba_hull hb_tri hΔ_pos
    · exact hullEdge_notMem_deg_fanTri D hv_inj hv_hull hv_adj hv0_lt hv_turn hlast_pos
        hb_not hb_tri hΔ_zero

private theorem hull_fan_angle_sum_eq_v0 {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi) :
    (∑ j : Fin (r + 1),
      InnerProductGeometry.angle (zpos D.pos (v ⟨j.val + 1, by omega⟩) - zpos D.pos (v 0))
        (zpos D.pos (v ⟨j.val + 2, by omega⟩) - zpos D.pos (v 0))) =
      InnerProductGeometry.angle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos (v (0 - 1)) - zpos D.pos (v 0)) := by
  let p := zpos D.pos
  let u : Fin (r + 2) → ℂ := fun m => p (v ⟨m.val + 1, by omega⟩) - p (v 0)
  have hu_ne (m : Fin (r + 2)) : u m ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hv_inj ⟨m.val + 1, by omega⟩ (by dsimp; omega)).2
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hd0_eq : u 0 = p (v 1) - p (v 0) := by
    change p (v ⟨1, by omega⟩) - p (v 0) = _
    rw [h1_fin]
  have hmo_u (a b : Fin (r + 2)) (hab : a ≤ b) : dirAngle (u 0) (u a) ≤ dirAngle (u 0) (u b) := by
    rw [hd0_eq]
    exact hullCycle_mono D hv_inj hv_hull hv0_lt a.val b.val hab (by omega)
  have hzc_u (a b : Fin (r + 2)) (hab : a ≤ b) : 0 ≤ zcross (u a) (u b) := by
    have hne := (hull_v_sub_v0_ne_zero D hv_inj ⟨b.val + 1, by omega⟩ (by dsimp; omega)).1
    exact zcross_nonneg_of_dirAngle_le (hu_ne 0) (hu_ne a) (hu_ne b) (hmo_u a b hab)
      (hd0_eq ▸ (hv0_lt _ hne).le)
  have htele : ∀ m : ℕ, (hm : m ≤ r + 1) →
      (∑ j : Fin m,
        InnerProductGeometry.angle (u ⟨j.val, by omega⟩) (u ⟨j.val + 1, by omega⟩)) =
      InnerProductGeometry.angle (u 0) (u ⟨m, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; simp [InnerProductGeometry.angle_self (hu_ne 0)]
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have ha1 := hzc_u 0 ⟨m, by omega⟩ (Fin.zero_le _)
      have ha2 := hzc_u ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      have ha3 := hzc_u 0 ⟨m + 1, by omega⟩ (Fin.zero_le _)
      have hle : InnerProductGeometry.angle (u 0) (u ⟨m, by omega⟩) ≤
          InnerProductGeometry.angle (u 0) (u ⟨m + 1, by omega⟩) := by
        rw [← dirAngle_eq_angle_of_nonneg (hu_ne 0) (hu_ne ⟨m, by omega⟩) ha1,
          ← dirAngle_eq_angle_of_nonneg (hu_ne 0) (hu_ne ⟨m + 1, by omega⟩) ha3]
        exact hmo_u ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
      exact angle_add_angle_eq_of_nonneg_zcross (hu_ne 0) (hu_ne ⟨m, by omega⟩)
        (hu_ne ⟨m + 1, by omega⟩) ha1 ha2 ha3 hle
  have h0m1 : (0 : Fin (r + 3)) - 1 = ⟨r + 2, by omega⟩ :=
    sub_eq_iff_eq_add.mpr (hull_lastIdx_add_one r).symm
  simpa only [u, hd0_eq, h0m1] using htele (r + 1) le_rfl

private theorem hull_mid_vertex_angle_add {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi)
    (k : Fin r) :
    InnerProductGeometry.angle
        (zpos D.pos (v ⟨k.val + 3, by omega⟩) - zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v 0) - zpos D.pos (v ⟨k.val + 2, by omega⟩)) +
      InnerProductGeometry.angle
        (zpos D.pos (v ⟨k.val + 1, by omega⟩) - zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v 0) - zpos D.pos (v ⟨k.val + 2, by omega⟩)) =
      InnerProductGeometry.angle
        (zpos D.pos (v ((⟨k.val + 2, by omega⟩ : Fin (r + 3)) + 1)) -
          zpos D.pos (v ⟨k.val + 2, by omega⟩))
        (zpos D.pos (v ((⟨k.val + 2, by omega⟩ : Fin (r + 3)) - 1)) -
          zpos D.pos (v ⟨k.val + 2, by omega⟩)) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let w := v ⟨k.val + 2, by omega⟩
  let prev := v ⟨k.val + 1, by omega⟩
  let next := v ⟨k.val + 3, by omega⟩
  let a := p prev - p w
  let b := p (v 0) - p w
  let c := p next - p w
  have ha : a ≠ 0 := sub_ne_zero.mpr fun h => by
    have h1 := congrArg Fin.val (hv_inj (hp_inj h))
    dsimp at h1
    omega
  have hb : b ≠ 0 := sub_ne_zero.mpr fun h => by
    have h1 := congrArg Fin.val (hv_inj (hp_inj h))
    dsimp at h1
    omega
  have hc : c ≠ 0 := sub_ne_zero.mpr fun h => by
    have h1 := congrArg Fin.val (hv_inj (hp_inj h))
    dsimp at h1
    omega
  have hd0 := (hull_v_sub_v0_ne_zero D hv_inj 1 (by simp only [Fin.val_one]; omega)).2
  have hzc_u (i j : Fin (r + 2)) (hij : i ≤ j) :
      0 ≤ zcross (p (v ⟨i.val + 1, by omega⟩) - p (v 0))
        (p (v ⟨j.val + 1, by omega⟩) - p (v 0)) :=
    zcross_nonneg_of_dirAngle_le hd0
      (hull_v_sub_v0_ne_zero D hv_inj ⟨i.val + 1, by omega⟩ (by dsimp; omega)).2
      (hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 1, by omega⟩ (by dsimp; omega)).2
      (hullCycle_mono D hv_inj hv_hull hv0_lt i.val j.val hij (by omega))
      (hv0_lt _ (hull_v_sub_v0_ne_zero D hv_inj ⟨j.val + 1, by omega⟩ (by dsimp; omega)).1).le
  have hcb : 0 ≤ zcross c b := by
    rw [show zcross c b = zcross (p w - p (v 0)) (p next - p (v 0)) by
      simp only [c, b, zcross, Complex.sub_re, Complex.sub_im]; ring]
    exact hzc_u ⟨k.val + 1, by omega⟩ ⟨k.val + 2, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hba : 0 ≤ zcross b a := by
    rw [show zcross b a = zcross (p prev - p (v 0)) (p w - p (v 0)) by
      simp only [b, a, zcross, Complex.sub_re, Complex.sub_im]; ring]
    exact hzc_u ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega))
  have hca : 0 ≤ zcross c a := by
    have hz := (hv_hull ⟨k.val + 2, by omega⟩).2 prev
    rwa [fin_mk_add_one (by omega)] at hz
  have hle : InnerProductGeometry.angle c b ≤ InnerProductGeometry.angle c a := by
    by_cases hlt : dirAngle c b < Real.pi
    · rw [← dirAngle_eq_angle_of_nonneg hc hb hcb, ← dirAngle_eq_angle_of_nonneg hc ha hca]
      exact dirAngle_le_of_zcross_nonneg hc hb ha hlt hba
    · push Not at hlt
      have hang_cb : InnerProductGeometry.angle c b = Real.pi := by
        linarith only [hlt, dirAngle_eq_angle_of_nonneg hc hb hcb,
          InnerProductGeometry.angle_le_pi c b]
      rcases InnerProductGeometry.angle_eq_pi_iff.mp hang_cb with ⟨_, s, hs_neg, hb_eq⟩
      have hzc_ca0 : zcross c a = 0 := by
        have hmul : zcross b a = s * zcross c a := hb_eq ▸ zcross_real_mul_left s c a
        exact le_antisymm (nonpos_of_mul_nonneg_right (hmul ▸ hba) hs_neg) hca
      let t := zdot c a / ‖c‖ ^ 2
      have ha_eq : a = (t : ℂ) * c := complex_eq_proj_of_zcross_zero hc hzc_ca0
      have ht_ne : t ≠ 0 := fun h0 => ha (by rw [ha_eq, h0, Complex.ofReal_zero, zero_mul])
      rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
      · rw [hang_cb, InnerProductGeometry.angle_eq_pi_iff.mpr
          ⟨hc, t, ht_neg, by rw [ha_eq, ← Complex.real_smul]⟩]
      · exfalso
        have hturn := hv_turn ⟨k.val + 1, by omega⟩
        have hk1_p2 : (⟨k.val + 1, by omega⟩ : Fin (r + 3)) + 2 = ⟨k.val + 3, by omega⟩ := Fin.ext
          (by change (k.val + 1 + 2 % (r + 3)) % (r + 3) = k.val + 3
              rw [Nat.mod_eq_of_lt (by omega : 2 < r + 3), Nat.mod_eq_of_lt (by omega)])
        rw [fin_mk_add_one (by omega), hk1_p2] at hturn
        have hzc_ac : zcross (-a) c = 0 := by
          rw [ha_eq]
          simp only [zcross, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        have hneg_a_eq : -a = (-t : ℝ) • c := by
          rw [Complex.real_smul, ha_eq]
          push_cast
          ring
        have hang_ac : InnerProductGeometry.angle (-a) c = Real.pi :=
          InnerProductGeometry.angle_eq_pi_iff.mpr ⟨neg_ne_zero.mpr ha, -(t⁻¹),
            neg_lt_zero.mpr (inv_pos.mpr ht_pos), by
              rw [hneg_a_eq, smul_smul, neg_mul_neg, inv_mul_cancel₀ ht_pos.ne', one_smul]⟩
        rw [show p w - p prev = -a by simp only [a]; ring,
          dirAngle_eq_angle_of_nonneg (neg_ne_zero.mpr ha) hc hzc_ac.symm.le, hang_ac] at hturn
        exact lt_irrefl Real.pi hturn
  rw [fin_mk_add_one (by omega), fin_mk_sub_one (by omega),
    ← angle_add_angle_eq_of_nonneg_zcross hc hb ha hcb hba hca hle,
    InnerProductGeometry.angle_comm b a]

private theorem hull_interior_angle_sum {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi) :
    (∑ k : Fin (r + 3),
      InnerProductGeometry.angle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k))) =
      ((r + 1 : ℕ) : ℝ) * Real.pi := by
  let p := zpos D.pos
  let u : Fin (r + 2) → ℂ := fun m => p (v ⟨m.val + 1, by omega⟩) - p (v 0)
  let ang : Fin (r + 3) → ℝ := fun k =>
    InnerProductGeometry.angle (p (v (k + 1)) - p (v k)) (p (v (k - 1)) - p (v k))
  have h1_fin : (⟨1, by omega⟩ : Fin (r + 3)) = 1 :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < r + 3)).symm
  have hu_ne (m : Fin (r + 2)) : u m ≠ 0 :=
    (hull_v_sub_v0_ne_zero D hv_inj ⟨m.val + 1, by omega⟩ (by dsimp; omega)).2
  have htri (j : Fin (r + 1)) :
      InnerProductGeometry.angle (u j.castSucc) (u j.succ) +
      InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
        (p (v 0) - p (v ⟨j.val + 1, by omega⟩)) +
      InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
        (p (v 0) - p (v ⟨j.val + 2, by omega⟩)) = Real.pi := by
    have hpi := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi (u j.castSucc)
      (hu_ne j.succ)
    have hsub_ang (a b : Fin (r + 2)) :
        InnerProductGeometry.angle (u a) (u a - u b) =
          InnerProductGeometry.angle (p (v ⟨b.val + 1, by omega⟩) - p (v ⟨a.val + 1, by omega⟩))
            (p (v 0) - p (v ⟨a.val + 1, by omega⟩)) := by
      rw [← InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
      congr 1 <;> simp only [u] <;> ring
    rwa [hsub_ang j.castSucc j.succ, hsub_ang j.succ j.castSucc] at hpi
  have hsum_tri :
      (∑ j : Fin (r + 1), InnerProductGeometry.angle (u j.castSucc) (u j.succ)) +
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 1, by omega⟩))) +
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 2, by omega⟩))) = ((r + 1 : ℕ) : ℝ) * Real.pi := by
    have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (r + 1))) = Finset.univ)
      (fun j _ => htri j)
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
  have hsum1 : (∑ j : Fin (r + 1), InnerProductGeometry.angle (u j.castSucc) (u j.succ)) = ang 0 :=
    hull_fan_angle_sum_eq_v0 D hv_inj hv_hull hv0_lt
  have hsum2 :
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 2, by omega⟩) - p (v ⟨j.val + 1, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 1, by omega⟩))) =
      ang 1 + ∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 3, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    dsimp only [ang]
    rw [show (1 : Fin (r + 3)) + 1 = ⟨2, by omega⟩ from h1_fin ▸ fin_mk_add_one (by omega),
      sub_self, show (⟨(0 : Fin (r + 1)).val + 1, by omega⟩ : Fin (r + 3)) = 1 from h1_fin]
    rfl
  have hsum3 :
      (∑ j : Fin (r + 1),
        InnerProductGeometry.angle (p (v ⟨j.val + 1, by omega⟩) - p (v ⟨j.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨j.val + 2, by omega⟩))) =
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 1, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) + ang ⟨r + 2, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    dsimp only [ang]
    rw [hull_lastIdx_add_one r, fin_mk_sub_one (by omega), InnerProductGeometry.angle_comm]
    rfl
  have hmid_sum :
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 3, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) +
      (∑ k : Fin r,
        InnerProductGeometry.angle (p (v ⟨k.val + 1, by omega⟩) - p (v ⟨k.val + 2, by omega⟩))
          (p (v 0) - p (v ⟨k.val + 2, by omega⟩))) = ∑ k : Fin r, ang ⟨k.val + 2, by omega⟩ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      hull_mid_vertex_angle_add D hv_inj hv_hull hv0_lt hv_turn k
  have hsplit_all : (∑ k : Fin (r + 3), ang k) =
      ang 0 + (ang 1 + ((∑ k : Fin r, ang ⟨k.val + 2, by omega⟩) + ang ⟨r + 2, by omega⟩)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    change (∑ i : Fin (r + 2), ang ⟨i.val + 1, by omega⟩) = _
    rw [Fin.sum_univ_succ]
    congr 1
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hsum1, hsum2, hsum3] at hsum_tri
  rw [hsplit_all]
  linarith only [hsum_tri, hmid_sum]

private theorem sortedFinsetFun {V : Type*} (S : Finset V) (f : V → ℝ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) :
    ∃ g : Fin S.card → V,
      (∀ i, g i ∈ S) ∧
      Function.Injective g ∧
      (∀ i j : Fin S.card, i < j → f (g i) < f (g j)) ∧
      (∀ x ∈ S, ∃ i, g i = x) := by
  classical
  have himg : (S.image f).card = S.card := Finset.card_image_of_injOn hf
  let emb := (S.image f).orderEmbOfFin himg
  let g : Fin S.card → V := fun i =>
    Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image f) himg i))
  have hg_spec : ∀ i, g i ∈ S ∧ f (g i) = emb i := fun i =>
    Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem (S.image f) himg i))
  refine ⟨g, fun i => (hg_spec i).1, ?_, ?_, ?_⟩
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := emb.strictMono hlt
      rw [← (hg_spec i).2, ← (hg_spec j).2] at this
      exact absurd (congrArg f hij) this.ne
    · rfl
    · have := emb.strictMono hgt
      rw [← (hg_spec i).2, ← (hg_spec j).2] at this
      exact absurd (congrArg f hij).symm this.ne
  · intro i j hij
    rw [(hg_spec i).2, (hg_spec j).2]
    exact emb.strictMono hij
  · intro x hx
    have hfx : f x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem f hx
    rcases hfx with ⟨i, hi⟩
    refine ⟨i, hf _ (hg_spec i).1 x hx ((hg_spec i).2.trans hi)⟩

private theorem zcross_pos_of_dirAngle_wrap {d₀ a b : ℂ} (hd₀ : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ b < dirAngle d₀ a)
    (hwrap : dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have ha_ico := dirAngle_mem_Ico d₀ a
  have hb_ico := dirAngle_mem_Ico d₀ b
  have hpi_lt : Real.pi < dirAngle d₀ a := by linarith [hb_ico.1]
  have hzc_ad : 0 < zcross a d₀ := by
    have hle : ¬ 0 ≤ zcross d₀ a := by
      intro hnn
      have heq := dirAngle_eq_angle_of_nonneg hd₀ ha hnn
      linarith [InnerProductGeometry.angle_le_pi d₀ a]
    have hlt : zcross d₀ a < 0 := lt_of_not_ge hle
    have hid : zcross a d₀ = -zcross d₀ a := by simp [zcross]; ring
    linarith
  rcases eq_or_lt_of_le hb_ico.1 with hb0 | hb_pos
  · have hda_eq0 : dirAngle d₀ b = 0 := hb0.symm
    have hb_zc : zcross d₀ b = 0 := by
      have h1 := zcross_nonneg_of_dirAngle_le hd₀ hd₀ hb
        (by rw [dirAngle_self hd₀, hda_eq0]) (by rw [hda_eq0]; exact Real.pi_pos.le)
      have h2 := zcross_nonneg_of_dirAngle_le hd₀ hb hd₀
        (by rw [dirAngle_self hd₀, hda_eq0]) (by rw [dirAngle_self hd₀]; exact Real.pi_pos.le)
      have hid : zcross b d₀ = -zcross d₀ b := by simp [zcross]; ring
      linarith
    rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd₀ hb hb_zc (by linarith [Real.pi_pos]) with
      ⟨r, hr, hbr⟩
    have hmul : zcross a b = r * zcross a d₀ := by
      rw [hbr]
      simp only [zcross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; ring
    rw [hmul]
    exact mul_pos hr hzc_ad
  · have hang_ad : InnerProductGeometry.angle a d₀ = 2 * Real.pi - dirAngle d₀ a := by
      rw [angle_eq_dirAngle_sub hd₀ ha hd₀ hzc_ad]
      have h0d : dirAngle d₀ d₀ = 0 := dirAngle_self hd₀
      split_ifs with hlt
      · linarith
      · rw [h0d]; ring
    have hang_da : InnerProductGeometry.angle d₀ a = 2 * Real.pi - dirAngle d₀ a := by
      rw [InnerProductGeometry.angle_comm]; exact hang_ad
    have hzc_neg : 0 < zcross d₀ (-a) := by
      have hid : zcross d₀ (-a) = zcross a d₀ := by
        simp only [zcross, Complex.neg_re, Complex.neg_im]; ring
      linarith
    have hda_neg : dirAngle d₀ (-a) = dirAngle d₀ a - Real.pi := by
      rw [dirAngle_eq_angle_of_nonneg hd₀ (neg_ne_zero.mpr ha) hzc_neg.le,
        InnerProductGeometry.angle_neg_right, hang_da]
      ring
    have hdiff_lt : dirAngle d₀ (-a) - dirAngle d₀ b < Real.pi := by
      linarith [ha_ico.2]
    have hzc_bna : 0 < zcross b (-a) :=
      zcross_pos_of_dirAngle_lt hd₀ hb (neg_ne_zero.mpr ha) (by linarith) hdiff_lt
    have hid : zcross a b = zcross b (-a) := by
      simp only [zcross, Complex.neg_re, Complex.neg_im]; ring
    linarith

open Classical in
private noncomputable def leftTriVertex {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (u v : V) : V :=
  if h : H.Adj u v ∧
      ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)
  then Classical.choose (exists_adj_in_leftHalf D hdisj hmax h.1 h.2.choose_spec)
  else u

private theorem leftTriVertex_spec {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u v : V} (huv : H.Adj u v)
    (hex : ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    IsLeftEmptyTri (zpos D.pos) H u v (leftTriVertex D hdisj hmax u v) := by
  have hcond : H.Adj u v ∧
      ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u) :=
    ⟨huv, hex⟩
  dsimp only [leftTriVertex]
  rw [dite_eq_left hcond]
  exact Classical.choose_spec (exists_adj_in_leftHalf D hdisj hmax huv hex.choose_spec)

private theorem leftTriVertex_rot {V : Type*} [Finite V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u v : V} (huv : H.Adj u v)
    (hex : ∃ w₀ : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    let w := leftTriVertex D hdisj hmax u v
    (H.Adj v w ∧
      ∃ w₀ : V, 0 < zcross (zpos D.pos w - zpos D.pos v) (zpos D.pos w₀ - zpos D.pos v)) ∧
    leftTriVertex D hdisj hmax v w = u := by
  let p := zpos D.pos
  let w := leftTriVertex D hdisj hmax u v
  have hw := leftTriVertex_spec D hdisj hmax huv hex
  have hzc : 0 < zcross (p w - p v) (p u - p v) := by
    rw [zcross_tri_rot]; exact hw.1
  have hrot : IsLeftEmptyTri p H v w u := by
    refine ⟨hzc, huv.symm, hw.2.1.symm, fun z hzv hzw hzu hz_mem => ?_⟩
    exact hw.2.2.2 z hzu hzv hzw (closedTri_rot.mpr hz_mem)
  have hex_vw : ∃ w₀ : V, 0 < zcross (p w - p v) (p w₀ - p v) := ⟨u, hzc⟩
  have hw_vw := leftTriVertex_spec D hdisj hmax hw.2.2.1 hex_vw
  refine ⟨⟨hw.2.2.1, hex_vw⟩, ?_⟩
  exact exists_adj_in_leftHalf_unique D hdisj hw.2.2.1 hw_vw hrot

private theorem leftTriVertex_eq_sorted_next_inner {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u : V} {d₀ : ℂ} (hd0 : d₀ ≠ 0)
    (hall : ∀ x : V, H.Adj u x →
      ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u))
    {k : ℕ} (hk3 : 3 ≤ k) {g : Fin k → V}
    (hg_mem : ∀ i, g i ∈ H.neighborFinset u)
    (hg_mono : ∀ i j : Fin k, i < j →
      dirAngle d₀ (zpos D.pos (g i) - zpos D.pos u) <
        dirAngle d₀ (zpos D.pos (g j) - zpos D.pos u))
    (hg_surj : ∀ x ∈ H.neighborFinset u, ∃ i, g i = x) (i : Fin k) :
    leftTriVertex D hdisj hmax u (g i) = g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
    0 < zcross (zpos D.pos (g i) - zpos D.pos u)
      (zpos D.pos (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) - zpos D.pos u) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let α : V → ℝ := fun x => dirAngle d₀ (p x - p u)
  let nextIdx : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let x := g i
  let y := g nextIdx
  let w := leftTriVertex D hdisj hmax u x
  have hne_sub (t : Fin k) : p (g t) - p u ≠ 0 :=
    sub_ne_zero.mpr fun h =>
      (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u (g t)).mp (hg_mem t))).symm (hp_inj h)
  have hx_adj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp (hg_mem i)
  have hy_adj : H.Adj u y := (SimpleGraph.mem_neighborFinset H u y).mp (hg_mem nextIdx)
  have hw_spec := leftTriVertex_spec D hdisj hmax hx_adj (hall x hx_adj)
  rcases hg_surj w ((SimpleGraph.mem_neighborFinset H u w).mpr hw_spec.2.1) with ⟨j, hjw⟩
  have hji : j ≠ i := fun hEq => by
    have hwx : w = x := hjw.symm.trans (congrArg g hEq)
    have h0 := hw_spec.1
    change 0 < zcross (p x - p u) (p w - p u) at h0
    rw [hwx, zcross_self] at h0
    exact lt_irrefl (0 : ℝ) h0
  have hj_eq : j = nextIdx := by
    by_contra hj_ne
    have hxw_zc : 0 < zcross (p x - p u) (p w - p u) := hw_spec.1
    have hxw_ne : p x - p u ≠ 0 := hne_sub i
    have hww_ne : p w - p u ≠ 0 := hjw ▸ hne_sub j
    have hyy_ne : p y - p u ≠ 0 := hne_sub nextIdx
    have hxw_ang_lt : InnerProductGeometry.angle (p x - p u) (p w - p u) < Real.pi := by
      refine lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi => ?_
      rcases InnerProductGeometry.angle_eq_pi_iff.mp hpi with ⟨_, s, _, hs⟩
      have h0 : zcross (p x - p u) (p w - p u) = 0 := by
        rw [hs, Complex.real_smul, zcross_real_mul_right, zcross_self, mul_zero]
      linarith only [hxw_zc, h0]
    rcases lt_or_gt_of_ne hji with hji_lt | hij_lt
    · have hα_wx : α w < α x := hjw ▸ hg_mono j i hji_lt
      have hwrap_xw : α w + 2 * Real.pi - α x < Real.pi := by
        have heq := angle_eq_dirAngle_sub hd0 hxw_ne hww_ne hxw_zc
        dsimp only [α] at hα_wx ⊢
        split_ifs at heq with hlt <;> linarith only [heq, hxw_ang_lt, hα_wx, hlt]
      rcases Nat.lt_or_ge (i.val + 1) k with hilt | hige
      · have hnext_eq : nextIdx = ⟨i.val + 1, hilt⟩ := Fin.ext (Nat.mod_eq_of_lt hilt)
        have hα_xy : α x < α y := hg_mono i nextIdx (hnext_eq.symm ▸ Fin.mk_lt_mk.mpr (by omega))
        have h1 := zcross_pos_of_dirAngle_lt hd0 hxw_ne hyy_ne hα_xy (by
          have hy_ico := dirAngle_mem_Ico d₀ (p y - p u)
          have hw_ico := dirAngle_mem_Ico d₀ (p w - p u)
          dsimp only [α] at hy_ico hwrap_xw ⊢
          linarith only [hy_ico.2, hw_ico.1, hwrap_xw])
        have h2 := zcross_pos_of_dirAngle_wrap hd0 hyy_ne hww_ne
          (by linarith only [hα_wx, hα_xy]) (by linarith only [hwrap_xw, hα_xy])
        exact no_neighbor_between_of_leftTri D hdisj hw_spec hy_adj h1 h2
      · have hk_pos : 0 < k := by omega
        have hnext_eq : nextIdx = ⟨0, hk_pos⟩ := Fin.ext (by
          change (i.val + 1) % k = 0
          rw [show i.val + 1 = k by omega, Nat.mod_self])
        have hj_pos : ⟨0, hk_pos⟩ < j :=
          lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le j.val)) fun h0 =>
            hj_ne (h0.symm.trans hnext_eq.symm)
        have hα_yw : α y < α w := by
          dsimp only [y]
          rw [hnext_eq, ← hjw]
          exact hg_mono ⟨0, hk_pos⟩ j hj_pos
        have h1 := zcross_pos_of_dirAngle_wrap hd0 hxw_ne hyy_ne
          (by linarith only [hα_wx, hα_yw]) (by linarith only [hwrap_xw, hα_yw])
        have h2 := zcross_pos_of_dirAngle_lt hd0 hyy_ne hww_ne hα_yw (by
          have hy_ico := dirAngle_mem_Ico d₀ (p y - p u)
          have hx_ico := dirAngle_mem_Ico d₀ (p x - p u)
          dsimp only [α] at hwrap_xw ⊢
          linarith only [hx_ico.2, hy_ico.1, hwrap_xw])
        exact no_neighbor_between_of_leftTri D hdisj hw_spec hy_adj h1 h2
    · have hilt : i.val + 1 < k := by omega
      have hnext_eq : nextIdx = ⟨i.val + 1, hilt⟩ := Fin.ext (Nat.mod_eq_of_lt hilt)
      have hα_xy : α x < α y := hg_mono i nextIdx (hnext_eq.symm ▸ Fin.mk_lt_mk.mpr (by omega))
      have hnj_lt : nextIdx < j := Fin.mk_lt_mk.mpr (by
        have hne_val : j.val ≠ i.val + 1 := fun h => hj_ne (Fin.ext (by
          dsimp only [nextIdx]
          rw [Nat.mod_eq_of_lt hilt, h]))
        have : i.val < j.val := hij_lt
        rw [Nat.mod_eq_of_lt hilt]
        omega)
      have hα_yw : α y < α w := hjw ▸ hg_mono nextIdx j hnj_lt
      have hxw_diff : α w - α x < Real.pi := by
        have heq := angle_eq_dirAngle_sub hd0 hxw_ne hww_ne hxw_zc
        dsimp only [α] at hα_xy hα_yw ⊢
        split_ifs at heq with hlt
        · linarith only [heq, hxw_ang_lt]
        · exact absurd (lt_trans hα_xy hα_yw) hlt
      exact no_neighbor_between_of_leftTri D hdisj hw_spec hy_adj
        (zcross_pos_of_dirAngle_lt hd0 hxw_ne hyy_ne hα_xy (by linarith only [hxw_diff, hα_yw]))
        (zcross_pos_of_dirAngle_lt hd0 hyy_ne hww_ne hα_yw (by linarith only [hxw_diff, hα_xy]))
  have hwy : w = y := hjw.symm.trans (congrArg g hj_eq)
  refine ⟨hwy, ?_⟩
  have h0 := hw_spec.1
  dsimp only [w] at hwy
  rwa [hwy] at h0

private theorem inner_vertex_angle_sum_le {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (u : V)
    (hall : ∀ x : V, H.Adj u x →
      ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    (∑ x ∈ H.neighborFinset u,
      InnerProductGeometry.angle (zpos D.pos x - zpos D.pos u)
        (zpos D.pos (leftTriVertex D hdisj hmax u x) - zpos D.pos u)) ≤
      2 * Real.pi := by
  classical
  let p := zpos D.pos
  let triNext := leftTriVertex D hdisj hmax
  let N := H.neighborFinset u
  by_cases hk2 : N.card ≤ 2
  · have hs := Finset.sum_le_sum fun x (_ : x ∈ N) =>
      InnerProductGeometry.angle_le_pi (p x - p u) (p (triNext u x) - p u)
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hcast : (N.card : ℝ) ≤ 2 := by exact_mod_cast hk2
    linarith only [hs, mul_le_mul_of_nonneg_right hcast Real.pi_pos.le]
  · have hk3 : 3 ≤ N.card := by omega
    rcases Finset.card_pos.mp (by omega : 0 < N.card) with ⟨x₀, hx₀⟩
    have hd0 : p x₀ - p u ≠ 0 := sub_ne_zero.mpr fun h =>
      (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x₀).mp hx₀)).symm (zpos_inj D.inj h)
    have hα_inj (x : V) (hx : x ∈ N) (y : V) (hy : y ∈ N) :
        dirAngle (p x₀ - p u) (p x - p u) = dirAngle (p x₀ - p u) (p y - p u) → x = y :=
      neighbor_dirAngle_inj D hd0 ((SimpleGraph.mem_neighborFinset H u x).mp hx)
        ((SimpleGraph.mem_neighborFinset H u y).mp hy)
    rcases sortedFinsetFun N (fun x => dirAngle (p x₀ - p u) (p x - p u)) hα_inj with
      ⟨g, hg_mem, hg_inj, hg_mono, hg_surj⟩
    let k := N.card
    let xs : Fin k → ℂ := fun i => p (g i) - p u
    have hxs_ne (i : Fin k) : xs i ≠ 0 := sub_ne_zero.mpr fun h =>
      (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u (g i)).mp (hg_mem i))).symm
        (zpos_inj D.inj h)
    have hnext (i : Fin k) :=
      leftTriVertex_eq_sorted_next_inner D hdisj hmax hd0 hall hk3 hg_mem hg_mono hg_surj i
    have htele := telescoping_cycle_angle_sum hk3 (p x₀ - p u) hd0 xs hxs_ne hg_mono
      (fun i => (hnext i).2)
    have hbij : (∑ x ∈ N, InnerProductGeometry.angle (p x - p u) (p (triNext u x) - p u)) =
        ∑ i : Fin k, InnerProductGeometry.angle (xs i)
          (xs ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
      symm
      refine Finset.sum_bij (fun i _ => g i) (fun i _ => hg_mem i)
        (fun _ _ _ _ h => hg_inj h)
        (fun x hx => let ⟨i, hi⟩ := hg_surj x hx; ⟨i, Finset.mem_univ _, hi⟩) (fun i _ => ?_)
      dsimp only [xs, triNext]
      rw [(hnext i).1]
    linarith only [htele, hbij]

private theorem hull_next_ne_prev {V : Type*} {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v) (k : Fin (r + 3)) : v (k + 1) ≠ v (k - 1) := fun h => by
  have h2 := congrArg (· - (k - 1)) (hv_inj h)
  rw [show k + 1 - (k - 1) = (2 : Fin (r + 3)) by abel, sub_self] at h2
  have h4 : (2 : ℕ) % (r + 3) = 0 := congrArg Fin.val h2
  rw [Nat.mod_eq_of_lt (by omega)] at h4
  omega

private theorem hull_vertex_neighbor_dirAngle_bounds {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    {r : ℕ} {v : Fin (r + 3) → V} (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (k : Fin (r + 3)) {x : V} (hx : x ∈ H.neighborFinset (v k)) :
    0 ≤ zcross (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos x - zpos D.pos (v k)) ∧
    0 ≤ zcross (zpos D.pos x - zpos D.pos (v k)) (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) ∧
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos x - zpos D.pos (v k)) ≤
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) ∧
    dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) ≤ Real.pi := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let u := v k
  let nxt := v (k + 1)
  let prv := v (k - 1)
  let d₀ := p nxt - p u
  have hnxt_adj : H.Adj u nxt := hv_adj k
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hv_adj (k - 1)).symm
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hnxt_adj).symm (hp_inj h)
  have hprv_ne : p prv - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hprv_adj).symm (hp_inj h)
  have hx_ne : p x - p u ≠ 0 := sub_ne_zero.mpr fun h =>
    (H.ne_of_adj ((SimpleGraph.mem_neighborFinset H u x).mp hx)).symm (hp_inj h)
  have hk_ne : nxt ≠ prv := hull_next_ne_prev hv_inj k
  have hzc1 : 0 ≤ zcross d₀ (p x - p u) := (hv_hull k).2 x
  have hzc2 : 0 ≤ zcross (p x - p u) (p prv - p u) := by
    have hz := (hv_hull (k - 1)).2 x
    rw [sub_add_cancel] at hz
    have hid : zcross (p u - p prv) (p x - p prv) = zcross (p x - p u) (p prv - p u) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]
      ring
    rwa [hid] at hz
  have hprv_zc : 0 ≤ zcross d₀ (p prv - p u) := (hv_hull k).2 prv
  have hprv_pi : dirAngle d₀ (p prv - p u) ≤ Real.pi := by
    rw [dirAngle_eq_angle_of_nonneg hd0 hprv_ne hprv_zc]
    exact InnerProductGeometry.angle_le_pi _ _
  refine ⟨hzc1, hzc2, ?_, hprv_pi⟩
  by_cases hpi : dirAngle d₀ (p x - p u) < Real.pi
  · exact dirAngle_le_of_zcross_nonneg hd0 hx_ne hprv_ne hpi hzc2
  · have hx_ang : InnerProductGeometry.angle d₀ (p x - p u) = Real.pi := by
      have := dirAngle_eq_angle_of_nonneg hd0 hx_ne hzc1
      linarith only [hpi, this, InnerProductGeometry.angle_le_pi d₀ (p x - p u)]
    rcases InnerProductGeometry.angle_eq_pi_iff.mp hx_ang with ⟨_, s, hs_neg, hx_eq⟩
    have hmul : zcross (p x - p u) (p prv - p u) = s * zcross d₀ (p prv - p u) := by
      rw [hx_eq, Complex.real_smul]
      exact zcross_real_mul_left s d₀ (p prv - p u)
    have hzc_p : zcross d₀ (p prv - p u) = 0 :=
      le_antisymm (nonpos_of_mul_nonneg_right (hmul ▸ hzc2) hs_neg) hprv_zc
    let t := zdot d₀ (p prv - p u) / ‖d₀‖ ^ 2
    have hs_zc : p prv - p u = (t : ℂ) * d₀ := complex_eq_proj_of_zcross_zero hd0 hzc_p
    have ht_ne : t ≠ 0 := fun h0 => hprv_ne (by rw [hs_zc, h0, Complex.ofReal_zero, zero_mul])
    have ht_neg : t < 0 := by_contra fun ht_nn => by
      have ht_pos : 0 < t := lt_of_le_of_ne (not_lt.mp ht_nn) ht_ne.symm
      exact hk_ne (neighbor_dirAngle_inj D hd0 hnxt_adj hprv_adj
        (by rw [hs_zc, dirAngle_real_mul ht_pos]))
    have hprv_eq : dirAngle d₀ (p prv - p u) = Real.pi := by
      rw [dirAngle_eq_angle_of_nonneg hd0 hprv_ne hprv_zc]
      exact InnerProductGeometry.angle_eq_pi_iff.mpr
        ⟨hd0, t, ht_neg, by rw [hs_zc, ← Complex.real_smul]⟩
    linarith only [hx_ang, dirAngle_eq_angle_of_nonneg hd0 hx_ne hzc1, hprv_eq]

private theorem hull_vertex_exists_left_of_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (k : Fin (r + 3)) {x : V} (hx : x ∈ H.neighborFinset (v k) \ {v (k - 1)}) :
    ∃ w₀ : V, 0 < zcross (zpos D.pos x - zpos D.pos (v k)) (zpos D.pos w₀ - zpos D.pos (v k)) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let u := v k
  let d₀ := p (v (k + 1)) - p u
  let prv := v (k - 1)
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hv_adj (k - 1)).symm
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hv_adj k)).symm (hp_inj h)
  have hprv_ne : p prv - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hprv_adj).symm (hp_inj h)
  have hxN : x ∈ H.neighborFinset u := Finset.sdiff_subset hx
  have hx_adj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp hxN
  have hx_ne : p x - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hx_adj).symm (hp_inj h)
  have hbd := hull_vertex_neighbor_dirAngle_bounds D hv_inj hv_hull hv_adj k hxN
  have hx_lt : dirAngle d₀ (p x - p u) < dirAngle d₀ (p prv - p u) :=
    lt_of_le_of_ne hbd.2.2.1 fun heq =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr
        (neighbor_dirAngle_inj D hd0 hx_adj hprv_adj heq))
  by_cases hdiff : dirAngle d₀ (p prv - p u) - dirAngle d₀ (p x - p u) < Real.pi
  · exact ⟨prv, zcross_pos_of_dirAngle_lt hd0 hx_ne hprv_ne hx_lt hdiff⟩
  · have hx0 : dirAngle d₀ (p x - p u) = 0 := by
      linarith only [(dirAngle_mem_Ico d₀ (p x - p u)).1, hbd.2.2.2, hdiff]
    have hx_zc := zcross_eq_zero_of_dirAngle_eq hd0 hd0 hx_ne
      (by rw [dirAngle_self hd0, hx0]) (hx0.symm ▸ Real.pi_pos.le)
    rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hx_ne hx_zc (hx0.symm ▸ Real.pi_pos) with
      ⟨rx, hrx, hpx⟩
    rcases zcross_noncollinear_left D hnoncol (hv_hull k).1 (hv_hull k).2 with ⟨w₀, hw₀⟩
    exact ⟨w₀, by rw [hpx, zcross_real_mul_left]; exact mul_pos hrx hw₀⟩

private theorem hull_vertex_leftTri_eq_next {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V} (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (k : Fin (r + 3)) {m : ℕ} {g : Fin m → V}
    (hg_mem : ∀ j, g j ∈ H.neighborFinset (v k) \ {v (k - 1)})
    (hg_mono : ∀ i j : Fin m, i < j →
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos (g i) - zpos D.pos (v k)) <
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k)) (zpos D.pos (g j) - zpos D.pos (v k)))
    (hg_surj : ∀ x ∈ H.neighborFinset (v k) \ {v (k - 1)}, ∃ i, g i = x) (j : Fin m) :
    leftTriVertex D hdisj hmax (v k) (g j) =
      if h : j.val + 1 < m then g ⟨j.val + 1, h⟩ else v (k - 1) := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let u := v k
  let prv := v (k - 1)
  let d₀ := p (v (k + 1)) - p u
  let α : V → ℝ := fun x => dirAngle d₀ (p x - p u)
  let x := g j
  let w := leftTriVertex D hdisj hmax u x
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj (hv_adj k)).symm (hp_inj h)
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hv_adj (k - 1)).symm
  have hxN : x ∈ H.neighborFinset u := Finset.sdiff_subset (hg_mem j)
  have hx_adj : H.Adj u x := (SimpleGraph.mem_neighborFinset H u x).mp hxN
  have hx_ne : p x - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hx_adj).symm (hp_inj h)
  have hw_spec := leftTriVertex_spec D hdisj hmax hx_adj
    (hull_vertex_exists_left_of_neighbor D hnoncol hv_inj hv_hull hv_adj k (hg_mem j))
  have hw_N : w ∈ H.neighborFinset u := (SimpleGraph.mem_neighborFinset H u w).mpr hw_spec.2.1
  have hw_ne : p w - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hw_spec.2.1).symm (hp_inj h)
  have hbd_x := hull_vertex_neighbor_dirAngle_bounds D hv_inj hv_hull hv_adj k hxN
  have hbd_w := hull_vertex_neighbor_dirAngle_bounds D hv_inj hv_hull hv_adj k hw_N
  have hx_lt_w : α x < α w :=
    dirAngle_lt_of_zcross_pos hd0 hx_ne hw_ne (hbd_x.2.2.1.trans hbd_x.2.2.2) hw_spec.1
  have hdiff_lt : α w - α x < Real.pi := by
    have hw_pi : α w ≤ Real.pi := hbd_w.2.2.1.trans hbd_w.2.2.2
    rcases eq_or_lt_of_le hw_pi with hw_eq | hw_lt
    · rcases eq_or_lt_of_le (dirAngle_mem_Ico d₀ (p x - p u)).1 with hx0 | hx_pos
      · exfalso
        have hx_zc0 := zcross_eq_zero_of_dirAngle_eq hd0 hd0 hx_ne
          (by rw [dirAngle_self hd0, hx0]) (hx0 ▸ Real.pi_pos.le)
        rcases pos_scale_of_zcross_zero_of_dirAngle_lt hd0 hx_ne hx_zc0 (hx0 ▸ Real.pi_pos) with
          ⟨sx, _, hsx⟩
        have hw_ang : InnerProductGeometry.angle d₀ (p w - p u) = Real.pi :=
          (dirAngle_eq_angle_of_nonneg hd0 hw_ne hbd_w.1).symm.trans hw_eq
        rcases InnerProductGeometry.angle_eq_pi_iff.mp hw_ang with ⟨_, sw, _, hsw⟩
        have hzc0 : zcross (p x - p u) (p w - p u) = 0 := by
          rw [hsx, hsw, Complex.real_smul, zcross_real_mul_left, zcross_real_mul_right,
            zcross_self, mul_zero, mul_zero]
        linarith only [hw_spec.1, hzc0]
      · linarith only [hw_eq, hx_pos]
    · linarith only [hw_lt, (dirAngle_mem_Ico d₀ (p x - p u)).1]
  have hα_lt_prv (z : V) (hz : z ∈ H.neighborFinset u \ {prv}) : α z < α prv :=
    lt_of_le_of_ne (hull_vertex_neighbor_dirAngle_bounds D hv_inj hv_hull hv_adj k
      (Finset.sdiff_subset hz)).2.2.1 fun heq =>
        (Finset.mem_sdiff.mp hz).2 (Finset.mem_singleton.mpr (neighbor_dirAngle_inj D hd0
          ((SimpleGraph.mem_neighborFinset H u z).mp (Finset.sdiff_subset hz)) hprv_adj heq))
  split_ifs with hjm
  · let y := g ⟨j.val + 1, hjm⟩
    have hy_adj : H.Adj u y :=
      (SimpleGraph.mem_neighborFinset H u y).mp (Finset.sdiff_subset (hg_mem ⟨j.val + 1, hjm⟩))
    have hy_ne : p y - p u ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hy_adj).symm (hp_inj h)
    have hxy_α : α x < α y := hg_mono j ⟨j.val + 1, hjm⟩ (Fin.mk_lt_mk.mpr (by omega))
    by_contra hwy
    have hyw_α : α y < α w := by
      by_cases hwp : w = prv
      · rw [hwp]
        exact hα_lt_prv y (hg_mem ⟨j.val + 1, hjm⟩)
      · rcases hg_surj w (Finset.mem_sdiff.mpr ⟨hw_N, Finset.mem_singleton.not.mpr hwp⟩) with
          ⟨i, hiw⟩
        have hj_lt_i : j < i := by_contra fun hle => by
          rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
          · exact hx_lt_w.ne (congrArg α hiw)
          · exact hx_lt_w.not_gt (hiw ▸ hg_mono i j hlt)
        have hj1_lt_i : ⟨j.val + 1, hjm⟩ < i := Fin.mk_lt_mk.mpr (by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt_i) with heq | hlt
          · exact absurd (hiw.symm.trans (congrArg g (Fin.ext heq.symm))) hwy
          · exact hlt)
        exact hiw ▸ hg_mono ⟨j.val + 1, hjm⟩ i hj1_lt_i
    exact no_neighbor_between_of_leftTri D hdisj hw_spec hy_adj
      (zcross_pos_of_dirAngle_lt hd0 hx_ne hy_ne hxy_α (by linarith only [hdiff_lt, hyw_α]))
      (zcross_pos_of_dirAngle_lt hd0 hy_ne hw_ne hyw_α (by linarith only [hdiff_lt, hxy_α]))
  · by_contra hwp
    rcases hg_surj w (Finset.mem_sdiff.mpr ⟨hw_N, Finset.mem_singleton.not.mpr hwp⟩) with ⟨i, hiw⟩
    have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hx_lt_w.ne (congrArg α hiw)
    · exact hx_lt_w.not_gt (hiw ▸ hg_mono i j hlt)

private theorem hull_vertex_angle_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (k : Fin (r + 3)) :
    (∑ x ∈ H.neighborFinset (v k) \ {v (k - 1)},
      InnerProductGeometry.angle (zpos D.pos x - zpos D.pos (v k))
        (zpos D.pos (leftTriVertex D hdisj hmax (v k) x) - zpos D.pos (v k))) =
      InnerProductGeometry.angle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k - 1)) - zpos D.pos (v k)) := by
  classical
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  let triNext := leftTriVertex D hdisj hmax
  let u := v k
  let nxt := v (k + 1)
  let prv := v (k - 1)
  let N_in := H.neighborFinset u \ {prv}
  let d₀ := p nxt - p u
  have hnxt_adj : H.Adj u nxt := hv_adj k
  have hprv_adj : H.Adj u prv := (sub_add_cancel k 1 ▸ hv_adj (k - 1)).symm
  have hd0 : d₀ ≠ 0 := sub_ne_zero.mpr fun h => (H.ne_of_adj hnxt_adj).symm (hp_inj h)
  have hk_ne : nxt ≠ prv := hull_next_ne_prev hv_inj k
  have hnxt_mem : nxt ∈ N_in :=
    Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset H u nxt).mpr hnxt_adj,
      Finset.mem_singleton.not.mpr hk_ne⟩
  have hα_inj (x : V) (hx : x ∈ N_in) (y : V) (hy : y ∈ N_in) :
      dirAngle d₀ (p x - p u) = dirAngle d₀ (p y - p u) → x = y :=
    neighbor_dirAngle_inj D hd0
      ((SimpleGraph.mem_neighborFinset H u x).mp (Finset.sdiff_subset hx))
      ((SimpleGraph.mem_neighborFinset H u y).mp (Finset.sdiff_subset hy))
  rcases sortedFinsetFun N_in (fun x => dirAngle d₀ (p x - p u)) hα_inj with
    ⟨g, hg_mem, hg_inj, hg_mono, hg_surj⟩
  let m := N_in.card
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨nxt, hnxt_mem⟩
  have hg0 : g ⟨0, hm_pos⟩ = nxt := by_contra fun hne => by
    rcases hg_surj nxt hnxt_mem with ⟨i0, hi0⟩
    have hi0_pos : ⟨0, hm_pos⟩ < i0 :=
      lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le i0.val)) fun h0 =>
        hne (congrArg g h0 |>.trans hi0)
    have hlt := hg_mono ⟨0, hm_pos⟩ i0 hi0_pos
    rw [hi0, dirAngle_self hd0] at hlt
    linarith only [hlt, (dirAngle_mem_Ico d₀ (p (g ⟨0, hm_pos⟩) - p u)).1]
  let xs : Fin (m + 1) → ℂ := fun i =>
    if h : i.val < m then p (g ⟨i.val, h⟩) - p u else p prv - p u
  have hxs0 : xs 0 = d₀ := by
    simp only [xs, Fin.val_zero, hm_pos, ↓reduceDIte, hg0, d₀]
  have hlast : xs (Fin.last m) = p prv - p u := by
    simp only [xs, Fin.val_last, lt_irrefl, ↓reduceDIte]
  have hxs_ne (i : Fin (m + 1)) : xs i ≠ 0 := by
    dsimp only [xs]
    split_ifs with hi
    · have hadj := (SimpleGraph.mem_neighborFinset H u _).mp
        (Finset.sdiff_subset (hg_mem ⟨i.val, hi⟩))
      exact sub_ne_zero.mpr fun h => (H.ne_of_adj hadj).symm (hp_inj h)
    · exact sub_ne_zero.mpr fun h => (H.ne_of_adj hprv_adj).symm (hp_inj h)
  have hxs_mono (i j : Fin (m + 1)) (hij : i < j) :
      dirAngle (xs 0) (xs i) < dirAngle (xs 0) (xs j) := by
    rw [hxs0]
    dsimp only [xs]
    split_ifs with hi hj hj
    · exact hg_mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · exact lt_of_le_of_ne (hull_vertex_neighbor_dirAngle_bounds D hv_inj hv_hull hv_adj k
        (Finset.sdiff_subset (hg_mem ⟨i.val, hi⟩))).2.2.1 fun heq =>
          (Finset.mem_sdiff.mp (hg_mem ⟨i.val, hi⟩)).2 (Finset.mem_singleton.mpr
            (neighbor_dirAngle_inj D hd0
              ((SimpleGraph.mem_neighborFinset H u _).mp (Finset.sdiff_subset (hg_mem ⟨i.val, hi⟩)))
              hprv_adj heq))
    · exact absurd hij (by simp only [Fin.lt_def]; omega)
    · exact absurd hij (by simp only [Fin.lt_def]; omega)
  have hnext (j : Fin m) : triNext u (g j) = if h : j.val + 1 < m then g ⟨j.val + 1, h⟩ else prv :=
    hull_vertex_leftTri_eq_next D hdisj hmax hnoncol hv_inj hv_hull hv_adj k hg_mem hg_mono
      hg_surj j
  have hxs_succ (j : Fin m) : xs j.succ = p (triNext u (g j)) - p u := by
    dsimp only [xs]
    rw [hnext j]
    simp only [Fin.val_succ]
    split_ifs <;> rfl
  have hxs_cast (j : Fin m) : xs j.castSucc = p (g j) - p u := by
    simp only [xs, Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.eta]
  have hzc_step (j : Fin m) : 0 < zcross (xs j.castSucc) (xs j.succ) := by
    rw [hxs_cast j, hxs_succ j]
    exact (leftTriVertex_spec D hdisj hmax
      ((SimpleGraph.mem_neighborFinset H u _).mp (Finset.sdiff_subset (hg_mem j)))
      (hull_vertex_exists_left_of_neighbor D hnoncol hv_inj hv_hull hv_adj k (hg_mem j))).1
  have htele := telescoping_arc_angle_sum xs hxs_ne hxs_mono hzc_step
    (by rw [hxs0, hlast]; exact (hv_hull k).2 prv)
  rw [hxs0, hlast] at htele
  have hbij : (∑ x ∈ N_in, InnerProductGeometry.angle (p x - p u) (p (triNext u x) - p u)) =
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) := by
    symm
    refine Finset.sum_bij (fun j _ => g j) (fun j _ => hg_mem j) (fun _ _ _ _ h => hg_inj h)
      (fun x hx => let ⟨j, hj⟩ := hg_surj x hx; ⟨j, Finset.mem_univ _, hj⟩) fun j _ => ?_
    rw [hxs_cast j, hxs_succ j]
  rw [hbij, htele]

open Classical in
private theorem outer_dirEdges_eq_rev_hull {V : Type*} [Fintype V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi) :
    ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
        (fun e => ¬ ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1)
          (zpos D.pos w - zpos D.pos e.1)) =
      (Finset.univ : Finset (Fin (r + 3))).image fun k => (v (k + 1), v k) := by
  let p := zpos D.pos
  ext ⟨b, a⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists, not_lt]
  constructor
  · rintro ⟨hba, hle⟩
    have hab_hull : IsHullEdge p a b := ⟨H.ne_of_adj hba.symm, fun w => by
      have hid : zcross (p b - p a) (p w - p a) = -zcross (p a - p b) (p w - p b) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      linarith only [hle w, hid]⟩
    rcases hullEdge_eq_of_isHullEdge D hnoncol hv_inj hv_hull hv_adj hv0_lt hv_turn
        hab_hull hba.symm with ⟨k, rfl, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, hEq⟩
    rcases Prod.ext_iff.mp hEq with ⟨rfl, rfl⟩
    refine ⟨(hv_adj k).symm, fun w => ?_⟩
    have hid : zcross (p (v k) - p (v (k + 1))) (p w - p (v (k + 1))) =
        -zcross (p (v (k + 1)) - p (v k)) (p w - p (v k)) := by
      simp only [zcross, Complex.sub_re, Complex.sub_im]
      ring
    linarith only [(hv_hull k).2 w, hid]

open Classical in
private theorem leftTri_fiber_eq {V : Type*} [Fintype V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    {u x : V}
    (hux : (u, x) ∈ ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
      (fun e => ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1)
        (zpos D.pos w - zpos D.pos e.1))) :
    let triNext := leftTriVertex D hdisj hmax
    let E_in := ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
      (fun e => ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1)
        (zpos D.pos w - zpos D.pos e.1))
    E_in.filter (fun e' => ({e'.1, e'.2, triNext e'.1 e'.2} : Finset V) = {u, x, triNext u x}) =
      {(u, x), (x, triNext u x), (triNext u x, u)} := by
  let p := zpos D.pos
  let triNext := leftTriVertex D hdisj hmax
  let edgeTri : V × V → Finset V := fun e => {e.1, e.2, triNext e.1 e.2}
  rcases Finset.mem_filter.mp hux with ⟨hux_dir, hux_in⟩
  have hux_adj : H.Adj u x := (Finset.mem_filter.mp hux_dir).2
  let w := triNext u x
  have hw := leftTriVertex_spec D hdisj hmax hux_adj hux_in
  have hrot1 := leftTriVertex_rot D hdisj hmax hux_adj hux_in
  have hrot2 := leftTriVertex_rot D hdisj hmax hrot1.1.1 hrot1.1.2
  have hrot1_eq : triNext x w = u := hrot1.2
  have hwu : triNext w u = x := by
    dsimp only [w]
    rw [hrot1.2] at hrot2
    exact hrot2.2
  let E_in := ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
    (fun e => ∃ w : V, 0 < zcross (p e.2 - p e.1) (p w - p e.1))
  have hx_in : (x, w) ∈ E_in :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrot1.1.1⟩, hrot1.1.2⟩
  have hw_in : (w, u) ∈ E_in := by
    have h2 := hrot2
    rw [hrot1.2] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1.1⟩, h2.1.2⟩
  have het_xw : edgeTri (x, w) = edgeTri (u, x) := by
    dsimp only [edgeTri]
    rw [hrot1_eq, Finset.pair_comm w u, Finset.insert_comm x u]
  have het_wu : edgeTri (w, u) = edgeTri (u, x) := by
    dsimp only [edgeTri]
    rw [hwu, Finset.insert_comm w u, Finset.pair_comm w x]
  ext ⟨u', x'⟩
  rw [Finset.mem_filter]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨he'_in, het'⟩
    have he'_adj : H.Adj u' x' := (Finset.mem_filter.mp (Finset.mem_filter.mp he'_in).1).2
    have hw' := leftTriVertex_spec D hdisj hmax he'_adj (Finset.mem_filter.mp he'_in).2
    let w' := triNext u' x'
    have het'' : edgeTri (u', x') = edgeTri (u, x) := het'
    have hu'_mem : u' ∈ edgeTri (u, x) := het'' ▸ Finset.mem_insert_self _ _
    have hx'_mem : x' ∈ edgeTri (u, x) :=
      het'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hw'_mem : w' ∈ edgeTri (u, x) :=
      het'' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne1 : u' ≠ x' := H.ne_of_adj he'_adj
    have hne2 : u' ≠ w' := H.ne_of_adj hw'.2.1
    have hne3 : x' ≠ w' := H.ne_of_adj hw'.2.2.1
    have hzc_uxw : 0 < zcross (p x - p u) (p w - p u) := hw.1
    have hzc_uxw' : 0 < zcross (p x' - p u') (p w' - p u') := hw'.1
    dsimp only [edgeTri] at hu'_mem hx'_mem hw'_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_mem hx'_mem hw'_mem
    rcases hu'_mem with hu_eq | hu_eq | hu_eq <;>
      rcases hx'_mem with hx_eq | hx_eq | hx_eq <;>
      rcases hw'_mem with hw_eq | hw_eq | hw_eq
    all_goals rw [hu_eq] at hne1 hne2
    all_goals rw [hx_eq] at hne1 hne3
    all_goals rw [hw_eq] at hne2 hne3
    all_goals first
      | exact absurd rfl hne1
      | exact absurd rfl hne2
      | exact absurd rfl hne3
      | exact Or.inl ⟨hu_eq, hx_eq⟩
      | exact Or.inr (Or.inl ⟨hu_eq, hx_eq⟩)
      | exact Or.inr (Or.inr ⟨hu_eq, hx_eq⟩)
      | (exfalso
         have hsum : zcross (p x' - p u') (p w' - p u') = -zcross (p x - p u) (p w - p u) := by
           rw [hu_eq, hx_eq, hw_eq]
           simp only [zcross, Complex.sub_re, Complex.sub_im]
           ring
         linarith only [hzc_uxw, hzc_uxw', hsum])
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]
      exact ⟨hux, rfl⟩
    · rw [h1, h2]
      exact ⟨hx_in, het_xw⟩
    · rw [h1, h2]
      exact ⟨hw_in, het_wu⟩

open Classical in
private theorem inner_dirEdges_card_and_angle_sum {V : Type*} [Fintype V] {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b)))) :
    let triNext := leftTriVertex D hdisj hmax
    let E_in := ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
      (fun e => ∃ w : V, 0 < zcross (zpos D.pos e.2 - zpos D.pos e.1)
        (zpos D.pos w - zpos D.pos e.1))
    let T := E_in.image fun e => ({e.1, e.2, triNext e.1 e.2} : Finset V)
    E_in.card = 3 * T.card ∧
    (∑ e ∈ E_in, InnerProductGeometry.angle (zpos D.pos e.2 - zpos D.pos e.1)
      (zpos D.pos (triNext e.1 e.2) - zpos D.pos e.1)) = (T.card : ℝ) * Real.pi := by
  let p := zpos D.pos
  let triNext := leftTriVertex D hdisj hmax
  let E_in := ((Finset.univ : Finset (V × V)).filter fun e => H.Adj e.1 e.2).filter
    (fun e => ∃ w : V, 0 < zcross (p e.2 - p e.1) (p w - p e.1))
  let edgeTri : V × V → Finset V := fun e => {e.1, e.2, triNext e.1 e.2}
  let T := E_in.image edgeTri
  have hfiber_triple (t : Finset V) (ht : t ∈ T) : ∃ u x : V,
      H.Adj u x ∧ (∃ w₀, 0 < zcross (p x - p u) (p w₀ - p u)) ∧
      E_in.filter (fun e' => edgeTri e' = t) = {(u, x), (x, triNext u x), (triNext u x, u)} ∧
      (u, x) ∉ ({(x, triNext u x), (triNext u x, u)} : Finset (V × V)) ∧
      (x, triNext u x) ∉ ({(triNext u x, u)} : Finset (V × V)) := by
    rcases Finset.mem_image.mp ht with ⟨⟨u, x⟩, hux, rfl⟩
    have hux_adj : H.Adj u x := (Finset.mem_filter.mp (Finset.mem_filter.mp hux).1).2
    have hux_in := (Finset.mem_filter.mp hux).2
    have hw := leftTriVertex_spec D hdisj hmax hux_adj hux_in
    refine ⟨u, x, hux_adj, hux_in, leftTri_fiber_eq D hdisj hmax hux, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact H.ne_of_adj hux_adj h
      · exact H.ne_of_adj hw.2.1 h
    · simp only [Finset.mem_singleton, Prod.ext_iff]
      rintro ⟨h, _⟩
      exact H.ne_of_adj hw.2.2.1 h
  constructor
  · rw [Finset.card_eq_sum_card_image edgeTri E_in]
    have hfc (t : Finset V) (ht : t ∈ T) : (E_in.filter (fun e' => edgeTri e' = t)).card = 3 := by
      rcases hfiber_triple t ht with ⟨_, _, _, _, hfeq, h12, h23⟩
      rw [hfeq, Finset.card_insert_of_notMem h12, Finset.card_insert_of_notMem h23,
        Finset.card_singleton]
    rw [Finset.sum_congr rfl hfc, Finset.sum_const, smul_eq_mul, mul_comm]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := E_in) (t := T)
      (fun e he => Finset.mem_image_of_mem edgeTri he)]
    have hterm (t : Finset V) (ht : t ∈ T) :
        ∑ e ∈ E_in.filter (fun e' => edgeTri e' = t),
          InnerProductGeometry.angle (p e.2 - p e.1) (p (triNext e.1 e.2) - p e.1) = Real.pi := by
      rcases hfiber_triple t ht with ⟨u, x, hux_adj, hux_in, hfeq, h12, h23⟩
      have hw := leftTriVertex_spec D hdisj hmax hux_adj hux_in
      have hrot1 := leftTriVertex_rot D hdisj hmax hux_adj hux_in
      have hrot2 := leftTriVertex_rot D hdisj hmax hrot1.1.1 hrot1.1.2
      have hwu : triNext (triNext u x) u = x := by
        dsimp only [triNext]
        rw [hrot1.2] at hrot2
        exact hrot2.2
      rw [hfeq, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      dsimp only
      have hrot1_eq : triNext x (triNext u x) = u := hrot1.2
      rw [hrot1_eq, hwu]
      have hwu_ne : p (triNext u x) - p u ≠ 0 := fun h0 =>
        lt_irrefl (0 : ℝ) (by have h := hw.1; rwa [h0, zcross_zero_right] at h)
      have hpi := InnerProductGeometry.angle_add_angle_sub_add_angle_sub_eq_pi (p x - p u) hwu_ne
      have h2 : InnerProductGeometry.angle (p x - p u) ((p x - p u) - (p (triNext u x) - p u)) =
          InnerProductGeometry.angle (p (triNext u x) - p x) (p u - p x) := by
        rw [← InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_comm]
        congr 1 <;> ring
      have h3 : InnerProductGeometry.angle (p (triNext u x) - p u)
          ((p (triNext u x) - p u) - (p x - p u)) =
          InnerProductGeometry.angle (p u - p (triNext u x)) (p x - p (triNext u x)) := by
        rw [← InnerProductGeometry.angle_neg_neg]
        congr 1 <;> ring
      rw [h2, h3] at hpi
      linarith only [hpi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private theorem max_crossingFree_edgeCount_le_aux {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {r : ℕ} {v : Fin (r + 3) → V}
    (hv_inj : Function.Injective v)
    (hv_hull : ∀ k : Fin (r + 3), IsHullEdge (zpos D.pos) (v k) (v (k + 1)))
    (hv_adj : ∀ k : Fin (r + 3), H.Adj (v k) (v (k + 1)))
    (hv0_lt : ∀ z : V, z ≠ v 0 →
      dirAngle (zpos D.pos (v 1) - zpos D.pos (v 0))
        (zpos D.pos z - zpos D.pos (v 0)) < Real.pi)
    (hv_turn : ∀ k : Fin (r + 3),
      dirAngle (zpos D.pos (v (k + 1)) - zpos D.pos (v k))
        (zpos D.pos (v (k + 2)) - zpos D.pos (v (k + 1))) < Real.pi) :
    H.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  let p := zpos D.pos
  let triNext := leftTriVertex D hdisj hmax
  let E_dir : Finset (V × V) := Finset.univ.filter fun e => H.Adj e.1 e.2
  have hE_dir : E_dir.card = 2 * H.edgeFinset.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow (u : V) : (∑ w : V, if H.Adj u w then 1 else 0) = H.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (Finset.ext fun w => by simp [SimpleGraph.mem_neighborFinset])
        fun _ _ => rfl
    simp_rw [hrow, SimpleGraph.sum_degrees_eq_twice_card_edges]
  let isInner : V × V → Prop := fun e => ∃ w : V, 0 < zcross (p e.2 - p e.1) (p w - p e.1)
  let E_in := E_dir.filter isInner
  let E_out := E_dir.filter fun e => ¬ isInner e
  have hE_split : E_dir.card = E_in.card + E_out.card :=
    (Finset.card_filter_add_card_filter_not (p := isInner) (s := E_dir)).symm
  have hE_out_eq : E_out = Finset.univ.image fun k : Fin (r + 3) => (v (k + 1), v k) := by
    convert outer_dirEdges_eq_rev_hull D hnoncol hv_inj hv_hull hv_adj hv0_lt hv_turn
  have hE_out_card : E_out.card = r + 3 := by
    rw [hE_out_eq, Finset.card_image_of_injective _ (fun _ _ h => hv_inj (Prod.ext_iff.mp h).2),
      Finset.card_univ, Fintype.card_fin]
  let T := E_in.image fun e => ({e.1, e.2, triNext e.1 e.2} : Finset V)
  let triAngle : V × V → ℝ := fun e =>
    InnerProductGeometry.angle (p e.2 - p e.1) (p (triNext e.1 e.2) - p e.1)
  have hE_in_card : E_in.card = 3 * T.card := by
    convert (inner_dirEdges_card_and_angle_sum D hdisj hmax).1
  have hT_angle : (∑ e ∈ E_in, triAngle e) = (T.card : ℝ) * Real.pi := by
    convert (inner_dirEdges_card_and_angle_sum D hdisj hmax).2
  let S_hull : Finset V := Finset.univ.image v
  have hS_card : S_hull.card = r + 3 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hr_le_n : r + 3 ≤ Fintype.card V := hS_card ▸ Finset.card_le_univ S_hull
  have hV_sum : (∑ e ∈ E_in, triAngle e) =
      ∑ u : V, ∑ x ∈ Finset.univ.filter (fun y => (u, y) ∈ E_in), triAngle (u, x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := E_in) (t := Finset.univ) (g := Prod.fst)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => Eq.symm <| Finset.sum_bij (fun x _ => (u, x))
      (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).2)
      (fun ⟨u', y'⟩ he => by
        rcases Finset.mem_filter.mp he with ⟨h1, rfl⟩
        exact ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      (fun _ _ => rfl)
  have hmem_out (u y : V) : (u, y) ∈ E_out ↔ ∃ k : Fin (r + 3), v (k + 1) = u ∧ v k = y := by
    rw [hE_out_eq, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Prod.ext_iff]
  have hN_in_not_hull (u : V) (hu : u ∉ S_hull) :
      Finset.univ.filter (fun y => (u, y) ∈ E_in) = H.neighborFinset u := Finset.ext fun y => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    refine ⟨fun hy => (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2, fun hadj =>
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by_contra fun hnot =>
        let ⟨k, hk, _⟩ := (hmem_out u y).mp (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hnot⟩)
        hu (Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, hk⟩)⟩⟩
  have hN_in_hull (k : Fin (r + 3)) :
      Finset.univ.filter (fun y => (v k, y) ∈ E_in) = H.neighborFinset (v k) \ {v (k - 1)} :=
    Finset.ext fun y => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      refine ⟨fun hy => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2, fun hyeq =>
        (Finset.mem_filter.mp ((hmem_out (v k) (v (k - 1))).mpr
          ⟨k - 1, by rw [sub_add_cancel], rfl⟩)).2 (hyeq ▸ (Finset.mem_filter.mp hy).2)⟩,
        fun ⟨hadj, hne⟩ => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, by_contra fun hnot => by
            rcases (hmem_out (v k) y).mp (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hnot⟩) with ⟨m, hm1, hm2⟩
            exact hne (hm2.symm.trans (congrArg v (eq_sub_of_add_eq (hv_inj hm1))))⟩⟩
  have hsplit_V : (∑ e ∈ E_in, triAngle e) =
      (∑ u ∈ Finset.univ \ S_hull, ∑ x ∈ H.neighborFinset u, triAngle (u, x)) +
      (∑ k : Fin (r + 3),
        InnerProductGeometry.angle (p (v (k + 1)) - p (v k)) (p (v (k - 1)) - p (v k))) := by
    rw [hV_sum, ← Finset.sum_sdiff (Finset.subset_univ S_hull)]
    congr 1
    · exact Finset.sum_congr rfl fun u hu => by rw [hN_in_not_hull u (Finset.mem_sdiff.mp hu).2]
    · rw [Finset.sum_image (fun _ _ _ _ h => hv_inj h)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [hN_in_hull k]
        exact hull_vertex_angle_sum_eq D hdisj hmax hnoncol hv_inj hv_hull hv_adj k
  have hbd_inner : (∑ u ∈ Finset.univ \ S_hull, ∑ x ∈ H.neighborFinset u, triAngle (u, x)) ≤
      ((Fintype.card V - (r + 3) : ℕ) : ℝ) * (2 * Real.pi) := by
    have hs := Finset.sum_le_sum (s := Finset.univ \ S_hull) fun u hu =>
      inner_vertex_angle_sum_le D hdisj hmax u fun x hadj =>
        have hx : x ∈ Finset.univ.filter (fun y => (u, y) ∈ E_in) :=
          hN_in_not_hull u (Finset.mem_sdiff.mp hu).2 ▸
            (SimpleGraph.mem_neighborFinset H u x).mpr hadj
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).2).2
    rwa [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S_hull),
      Finset.card_univ, hS_card, nsmul_eq_mul] at hs
  have hT_pi_le : (T.card : ℝ) * Real.pi ≤
      ((2 * (Fintype.card V - (r + 3)) + (r + 1) : ℕ) : ℝ) * Real.pi := by
    cast_linarith only [hT_angle, hsplit_V, hbd_inner,
      hull_interior_angle_sum D hv_inj hv_hull hv0_lt hv_turn]
  have hT_le : T.card ≤ 2 * (Fintype.card V - (r + 3)) + (r + 1) :=
    Nat.cast_le.mp (le_of_mul_le_mul_right hT_pi_le Real.pi_pos)
  omega

private theorem max_crossingFree_edgeCount_le {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (D : StraightLineDrawing V H)
    (hdisj : ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
    (hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
      (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
      (∃ a b : V, H.Adj a b ∧
        ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b))))
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    (hn : 3 ≤ Fintype.card V) :
    H.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  rcases exists_hullCycle D hmax hnoncol hn with
    ⟨r, v, hv_inj, hv_hull, hv_adj, hv0_lt, hv_turn⟩
  exact max_crossingFree_edgeCount_le_aux D hdisj hmax hnoncol hv_inj hv_hull hv_adj
    hv0_lt hv_turn

end PlanarEuler

/-- Euler straight-line planar edge bound: any crossing-free straight-line drawing
on `n ≥ 3` vertices has at most `3n - 6` edges. -/
public theorem StraightLineDrawing.edgeCount_le_three_mul_sub_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hn : 3 ≤ Fintype.card V) (hcr : D.crossingCount = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  rcases exists_max_crossingFree D hcr with ⟨H, DH, hGH, hpos, hdisj, hmax⟩
  have hle_H : H.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
    by_cases hcol : ∀ a b c : V,
        cross2 (sub2 (DH.pos b) (DH.pos a)) (sub2 (DH.pos c) (DH.pos a)) = 0
    · exact edgeCount_le_three_mul_sub_six_of_collinear DH hn hcol
    · exact max_crossingFree_edgeCount_le DH
        (by simpa [hpos] using hdisj) (by simpa [hpos] using hmax) hcol hn
  exact le_trans (Finset.card_le_card (SimpleGraph.edgeFinset_mono hGH)) hle_H

/-- Weak planar edge bound for all `n`: any crossing-free straight-line drawing
on `n` vertices has at most `3n` edges. -/
private theorem edgeCount_le_three_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V := by
  by_cases hn : 3 ≤ Fintype.card V
  · exact le_trans (StraightLineDrawing.edgeCount_le_three_mul_sub_six D hn hcr) (by omega)
  · have hdeg : ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) := by
      refine Finset.sum_le_sum fun v _ => ?_
      exact Nat.le_pred_of_lt (G.degree_lt_card_verts v)
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at hdeg
    have hle1 : Fintype.card V - 1 ≤ 1 := by omega
    have hle2 : 2 * G.edgeFinset.card ≤ Fintype.card V * 1 :=
      le_trans hdeg (Nat.mul_le_mul_left _ hle1)
    omega

/-- Base linear crossing lower bound: for every straight-line drawing of `G` on `n` vertices
with `e` edges, `cr(D) ≥ e - 3n`. -/
public theorem StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) :
    (G.edgeFinset.card : ℤ) - 3 * Fintype.card V ≤ D.crossingCount := by
  classical
  suffices h : ∀ k : ℕ, ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj]
      (D' : StraightLineDrawing V G'), D'.crossingCount = k →
      (G'.edgeFinset.card : ℤ) - 3 * Fintype.card V ≤ D'.crossingCount from
    h D.crossingCount G D rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G' _ D' hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have he := edgeCount_le_three_mul D' hk
      omega
    · have hnon : D'.crossingPairs.Nonempty := by
        rw [← Finset.card_pos, ← StraightLineDrawing.crossingCount_eq_card]
        omega
      rcases hnon with ⟨p, hp⟩
      induction p using Sym2.ind with | _ e₁ e₂
      have hp_mk := (StraightLineDrawing.mem_crossingPairs_mk D' e₁ e₂).mp hp
      let s₁ : Finset (Sym2 V) := {e₁}
      let G'' := G'.deleteEdges (s₁ : Set (Sym2 V))
      let D'' : StraightLineDrawing V G'' := D'.ofLE (G'.deleteEdges_le (s₁ : Set (Sym2 V)))
      have hsub : G''.edgeFinset = G'.edgeFinset \ s₁ := G'.edgeFinset_deleteEdges s₁
      have hcard_lt : D''.crossingCount < k := by
        rw [← hk, StraightLineDrawing.crossingCount_eq_card,
          StraightLineDrawing.crossingCount_eq_card]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
        · intro q hq
          induction q using Sym2.ind with | _ a b
          rw [StraightLineDrawing.mem_crossingPairs_mk] at hq ⊢
          refine ⟨SimpleGraph.edgeFinset_mono (SimpleGraph.deleteEdges_le _) hq.1,
            SimpleGraph.edgeFinset_mono (SimpleGraph.deleteEdges_le _) hq.2.1,
            hq.2.2.1, hq.2.2.2⟩
        · refine ⟨s(e₁, e₂), hp, fun hmem => ?_⟩
          have ha := ((StraightLineDrawing.mem_crossingPairs_mk D'' e₁ e₂).mp hmem).1
          rw [hsub] at ha
          exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_singleton_self e₁)
      have hih := ih D''.crossingCount hcard_lt G'' D'' rfl
      have hdel_card : G''.edgeFinset.card + 1 = G'.edgeFinset.card := by
        rw [hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hp_mk.1),
          Finset.card_singleton]
        have he1_pos : 0 < G'.edgeFinset.card := Finset.card_pos.mpr ⟨e₁, hp_mk.1⟩
        omega
      omega

/-! ### Section 3: Crossing number inequality and complete bipartite rectilinear bound -/

section CrossingInequality

private def sampleWeight {V : Type*} [Fintype V] (p : ℝ) (f : V → Bool) : ℝ :=
  ∏ v : V, if f v then p else 1 - p

private theorem sampleWeight_nonneg {V : Type*} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : V → Bool) : 0 ≤ sampleWeight p f := by
  refine Finset.prod_nonneg fun v _ => ?_
  split_ifs <;> linarith

private theorem sum_sampleWeight_filter {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset V) :
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = p ^ S.card := by
  let g : V → Bool → ℝ := fun v b =>
    if v ∈ S then (if b then p else 0) else (if b then p else 1 - p)
  have hprod : ∀ f : V → Bool,
      (if ∀ v ∈ S, f v = true then sampleWeight p f else 0) = ∏ v : V, g v (f v) := by
    intro f
    split_ifs with hf
    · dsimp only [sampleWeight]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp only [g]
      by_cases hvS : v ∈ S <;> cases hfv : f v <;> simp_all
    · push Not at hf
      rcases hf with ⟨v₀, hv₀, hfv₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
      dsimp only [g]
      simp [hv₀, hfv₀]
  have hfac : ∀ v : V, ∑ b : Bool, g v b = if v ∈ S then p else 1 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hv : v ∈ S
    · simp [g, hv]
    · simp [g, hv]
  calc
    (∑ f : V → Bool, if ∀ v ∈ S, f v = true then sampleWeight p f else 0)
        = ∑ f : V → Bool, ∏ v : V, g v (f v) := Finset.sum_congr rfl fun f _ => hprod f
    _ = ∏ v : V, ∑ b : Bool, g v b := (Fintype.prod_sum g).symm
    _ = ∏ v : V, (if v ∈ S then p else 1) := Finset.prod_congr rfl fun v _ => hfac v
    _ = ∏ _v ∈ S, p := by simp [Finset.prod_ite_mem]
    _ = p ^ S.card := Finset.prod_const p

private theorem edgeFinset_induce_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ a b
    have hadj : G.Adj a.val b.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp he)
    refine Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, fun v hv => ?_⟩
    rcases Sym2.mem_iff.mp (by simpa [Sym2.map_mk] using hv) with rfl | rfl
    · exact a.property
    · exact b.property
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.coe_injective h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_mem, hsub⟩
    induction e using Sym2.ind with | _ u v
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he_mem
    have hu : u ∈ S := hsub u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hsub v (Sym2.mem_mk_right u v)
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, by simp [Sym2.map_mk]⟩
    exact (G.induce (S : Set V)).mem_edgeFinset.mpr (SimpleGraph.induce_adj.mpr hadj)

private def pairVerts {V : Type*} [DecidableEq V] (q : Sym2 (Sym2 V)) : Finset V :=
  q.toFinset.biUnion Sym2.toFinset

private theorem crossingPairs_induce_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G) (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] :
    (D.induce S).crossingPairs.card ≤
      (D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S).card := by
  let liftEdge : Sym2 S → Sym2 V := Sym2.map Subtype.val
  let liftPair : Sym2 (Sym2 S) → Sym2 (Sym2 V) := Sym2.map liftEdge
  have hliftEdge_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.coe_injective
  have hliftPair_inj : Function.Injective liftPair := Sym2.map.injective hliftEdge_inj
  have himg : (D.induce S).crossingPairs.image liftPair ⊆
      D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    induction q' using Sym2.ind with | _ e₁ e₂
    have hq'_mk := (StraightLineDrawing.mem_crossingPairs_mk (D.induce S) e₁ e₂).mp hq'
    induction e₁ using Sym2.ind with | _ a b
    induction e₂ using Sym2.ind with | _ c d
    have hab : G.Adj a.val b.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp hq'_mk.1)
    have hcd : G.Adj c.val d.val :=
      SimpleGraph.induce_adj.mp ((G.induce (S : Set V)).mem_edgeFinset.mp hq'_mk.2.1)
    have hne : liftEdge s(a, b) ≠ liftEdge s(c, d) := fun h =>
      hq'_mk.2.2.1 (hliftEdge_inj h)
    have hx : D.Crosses (liftEdge s(a, b)) (liftEdge s(c, d)) := by
      have hx' := hq'_mk.2.2.2
      change (D.induce S).Crosses s(a, b) s(c, d) at hx'
      dsimp only [liftEdge]
      rw [Sym2.map_mk, Sym2.map_mk]
      rw [StraightLineDrawing.crosses_mk] at hx' ⊢
      exact hx'
    refine Finset.mem_filter.mpr ⟨?_, fun v hv => ?_⟩
    · simp only [liftPair, liftEdge, Sym2.map_mk]
      exact (StraightLineDrawing.mem_crossingPairs_mk D _ _).mpr
        ⟨G.mem_edgeFinset.mpr hab, G.mem_edgeFinset.mpr hcd, hne, hx⟩
    · simp only [pairVerts, liftPair, liftEdge, Sym2.map_mk, Finset.mem_biUnion,
        Sym2.mem_toFinset] at hv
      rcases hv with ⟨e, he, hve⟩
      rcases Sym2.mem_iff.mp he with rfl | rfl
      · rcases Sym2.mem_iff.mp hve with rfl | rfl <;> exact Subtype.coe_prop _
      · rcases Sym2.mem_iff.mp hve with rfl | rfl <;> exact Subtype.coe_prop _
  calc
    (D.induce S).crossingPairs.card
        = ((D.induce S).crossingPairs.image liftPair).card :=
          (Finset.card_image_of_injective _ hliftPair_inj).symm
    _ ≤ (D.crossingPairs.filter fun q => ∀ v ∈ pairVerts q, v ∈ S).card :=
          Finset.card_le_card himg

private theorem pairVerts_card_eq_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {q : Sym2 (Sym2 V)} (hq : q ∈ D.crossingPairs) : (pairVerts q).card = 4 := by
  induction q using Sym2.ind with | _ e₁ e₂
  have hmk := (StraightLineDrawing.mem_crossingPairs_mk D e₁ e₂).mp hq
  have he₁_set : e₁ ∈ G.edgeSet := G.mem_edgeFinset.mp hmk.1
  have he₂_set : e₂ ∈ G.edgeSet := G.mem_edgeFinset.mp hmk.2.1
  have hdisj := D.disjoint_of_crosses he₁_set he₂_set hmk.2.2.1 hmk.2.2.2
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  have hu₁v₁ : u₁ ≠ v₁ := G.ne_of_adj he₁_set
  have hu₂v₂ : u₂ ≠ v₂ := G.ne_of_adj he₂_set
  have hu₁u₂ : u₁ ≠ u₂ := fun h =>
    hdisj u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
  have hu₁v₂ : u₁ ≠ v₂ := fun h =>
    hdisj u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
  have hv₁u₂ : v₁ ≠ u₂ := fun h =>
    hdisj v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
  have hv₁v₂ : v₁ ≠ v₂ := fun h =>
    hdisj v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
  have heq : pairVerts s(s(u₁, v₁), s(u₂, v₂)) = {u₁, v₁, u₂, v₂} := by
    ext w
    simp only [pairVerts, Finset.mem_biUnion, Sym2.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, hw⟩
      rcases Sym2.mem_iff.mp he with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hw with h | h <;> simp [h]
    · rintro (hw | hw | hw | hw)
      · rw [hw]; exact ⟨s(u₁, v₁), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      · rw [hw]; exact ⟨s(u₁, v₁), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
      · rw [hw]; exact ⟨s(u₂, v₂), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      · rw [hw]; exact ⟨s(u₂, v₂), Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
  rw [heq]
  have h1 : u₁ ∉ ({v₁, u₂, v₂} : Finset V) := by simp [hu₁v₁, hu₁u₂, hu₁v₂]
  have h2 : v₁ ∉ ({u₂, v₂} : Finset V) := by simp [hv₁u₂, hv₁v₂]
  have h3 : u₂ ∉ ({v₂} : Finset V) := by simp [hu₂v₂]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_singleton]

end CrossingInequality

/-- Expected number of elements of `S` whose `verts` all survive independent vertex sampling
with probability `p` equals `∑ x ∈ S, p ^ (verts x).card`. -/
private theorem sum_sampleWeight_mul_filter_card {V α : Type*} [Fintype V] [DecidableEq V]
    (p : ℝ) (S : Finset α) (verts : α → Finset V) :
    (∑ f : V → Bool, sampleWeight p f *
      ((S.filter fun x => ∀ v ∈ verts x, f v = true).card : ℝ)) =
      ∑ x ∈ S, p ^ (verts x).card := by
  have hrow (f : V → Bool) :
      sampleWeight p f * ((S.filter fun x => ∀ v ∈ verts x, f v = true).card : ℝ) =
        ∑ x ∈ S, if ∀ v ∈ verts x, f v = true then sampleWeight p f else 0 := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  simp_rw [hrow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => sum_sampleWeight_filter p (verts x)

/-- Probabilistic-method bound for the crossing number inequality: for every straight-line
drawing `D` and probability `p ∈ [0, 1]`, `p ^ 2 * e - 3 * p * n ≤ p ^ 4 * cr(D)`. -/
private theorem crossingNumber_prob_bound {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V ≤ p ^ 4 * D.crossingCount := by
  classical
  let S : (V → Bool) → Finset V := fun f => Finset.univ.filter fun v => f v = true
  have hsum_le :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) -
        3 * (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) ≤
      ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) := by
    have hs :
        (∑ f : V → Bool, sampleWeight p f *
            (((G.induce (S f : Set V)).edgeFinset.card : ℝ) - 3 * ((S f).card : ℝ))) ≤
        ∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ) :=
      Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (by
        have hcast : (((G.induce (S f : Set V)).edgeFinset.card : ℤ) -
            3 * (Fintype.card ↥(S f) : ℤ) : ℝ) ≤ ((D.induce (S f)).crossingCount : ℝ) := by
          exact_mod_cast
            StraightLineDrawing.edgeCount_sub_three_mul_le_crossingCount (D.induce (S f))
        rw [Fintype.card_coe] at hcast
        push_cast at hcast
        exact hcast) (sampleWeight_nonneg hp0 hp1 f)
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hs
    have h3 : (∑ f : V → Bool, sampleWeight p f * (3 * ((S f).card : ℝ))) =
        3 * ∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    linarith
  have hV_sum : (∑ f : V → Bool, sampleWeight p f * ((S f).card : ℝ)) = p * Fintype.card V := by
    have h := sum_sampleWeight_mul_filter_card p (Finset.univ : Finset V) (fun v => {v})
    simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm] at h
    exact h
  have hE_sum :
      (∑ f : V → Bool, sampleWeight p f * ((G.induce (S f : Set V)).edgeFinset.card : ℝ)) =
        p ^ 2 * G.edgeFinset.card := by
    have h := sum_sampleWeight_mul_filter_card p G.edgeFinset Sym2.toFinset
    have he2 : ∀ e ∈ G.edgeFinset, e.toFinset.card = 2 := fun e he => by
      induction e using Sym2.ind with | _ u v
      have heq : (s(u, v) : Sym2 V).toFinset = {u, v} := by
        ext w
        simp [Sym2.mem_toFinset, Sym2.mem_iff]
      rw [heq, Finset.card_pair (G.ne_of_adj (G.mem_edgeFinset.mp he))]
    have hrhs : ∑ e ∈ G.edgeFinset, p ^ e.toFinset.card = p ^ 2 * G.edgeFinset.card := by
      rw [Finset.sum_congr rfl fun e he => by rw [he2 e he], Finset.sum_const, nsmul_eq_mul,
        mul_comm]
    rw [← hrhs, ← h]
    refine Finset.sum_congr rfl fun f _ => ?_
    congr 2
    rw [edgeFinset_induce_card (S f)]
    congr 1
    ext e
    simp [S, Sym2.mem_toFinset]
  have hCr_sum :
      (∑ f : V → Bool, sampleWeight p f * ((D.induce (S f)).crossingCount : ℝ)) ≤
        p ^ 4 * D.crossingCount := by
    have h := sum_sampleWeight_mul_filter_card p D.crossingPairs pairVerts
    have hrhs : ∑ q ∈ D.crossingPairs, p ^ (pairVerts q).card = p ^ 4 * D.crossingCount := by
      rw [Finset.sum_congr rfl fun q hq => by rw [pairVerts_card_eq_four D hq], Finset.sum_const,
        nsmul_eq_mul, StraightLineDrawing.crossingCount_eq_card, mul_comm]
    rw [← hrhs, ← h]
    refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ (sampleWeight_nonneg hp0 hp1 f)
    have hc := crossingPairs_induce_card_le D (S f)
    rw [← StraightLineDrawing.crossingCount_eq_card] at hc
    exact_mod_cast hc.trans_eq (congrArg Finset.card (Finset.filter_congr fun q _ => by simp [S]))
  linarith only [hsum_le, hV_sum, hE_sum, hCr_sum]

private theorem crossingCount_ge_cube_div_sixtyfour_mul_sq {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) (hn : 1 ≤ Fintype.card V)
    (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ D.crossingCount := by
  have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have he_pos : (0 : ℝ) < G.edgeFinset.card := by
    have : 4 * 1 ≤ G.edgeFinset.card := le_trans (Nat.mul_le_mul_left 4 hn) he
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  let p : ℝ := (4 * Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg (by norm_num) hn_pos.le) he_pos.le
  have hp1 : p ≤ 1 := by
    rw [div_le_one he_pos]
    exact_mod_cast he
  have hprob := crossingNumber_prob_bound D hp0 hp1
  have hcr_nn : (0 : ℝ) ≤ D.crossingCount := Nat.cast_nonneg _
  have hnum : (4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ) =
      p ^ 2 * G.edgeFinset.card - 3 * p * Fintype.card V := by
    dsimp only [p]
    field_simp [he_pos.ne']
    ring
  have hrhs : p ^ 4 * D.crossingCount =
      (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) * D.crossingCount := by
    dsimp only [p]
    ring
  have hstep : (4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ) ≤
      (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) * D.crossingCount := by
    linarith only [hprob, hnum, hrhs]
  have hc_pos : 0 < 256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4 :=
    div_pos (mul_pos (by norm_num) (pow_pos hn_pos 4)) (pow_pos he_pos 4)
  have hdiv : (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) =
      ((4 * (Fintype.card V : ℝ) ^ 2) / (G.edgeFinset.card : ℝ)) /
        (256 * (Fintype.card V : ℝ) ^ 4 / (G.edgeFinset.card : ℝ) ^ 4) := by
    field_simp [he_pos.ne', hn_pos.ne']
    ring
  rw [hdiv]
  exact (div_le_iff₀ hc_pos).mpr (hstep.trans_eq (mul_comm _ _))

/-- Straight-line restriction of the Crossing Number Inequality
([AjtaiChvatalNewbornSzemeredi1982], [Leighton1983], [Szekely1997]): for every straight-line
drawing `D` of `G` with `4 * n ≤ e`, `e ^ 3 ≤ 64 * n ^ 2 * D.crossingCount`. -/
public theorem StraightLineDrawing.cube_le_sixtyfour_mul_sq_mul_crossingCount {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : StraightLineDrawing V G) (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    G.edgeFinset.card ^ 3 ≤ 64 * Fintype.card V ^ 2 * D.crossingCount := by
  by_cases hn : 1 ≤ Fintype.card V
  · have hdiv := crossingCount_ge_cube_div_sixtyfour_mul_sq D hn he
    have hn_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hd_pos : 0 < 64 * (Fintype.card V : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hn_pos)
    have hreal : (G.edgeFinset.card : ℝ) ^ 3 ≤
        64 * (Fintype.card V : ℝ) ^ 2 * D.crossingCount :=
      (div_le_iff₀ hd_pos).mp hdiv |>.trans_eq (by ring)
    exact_mod_cast hreal
  · have hn0 : Fintype.card V = 0 := by omega
    have he0 : G.edgeFinset.card = 0 := by
      by_contra hne
      rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨e, _⟩
      induction e using Sym2.ind with | _ u _
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      omega
    simp [hn0, he0]

private theorem edgeFinset_completeBipartiteGraph_card (W₁ W₂ : Type*)
    [Fintype W₁] [Fintype W₂]
    [DecidableRel (completeBipartiteGraph W₁ W₂).Adj] :
    (completeBipartiteGraph W₁ W₂).edgeFinset.card = Fintype.card W₁ * Fintype.card W₂ := by
  have himg :
      (completeBipartiteGraph W₁ W₂).edgeFinset.card =
        (Finset.univ : Finset (W₁ × W₂)).card := by
    symm
    refine Finset.card_bij (fun x _ => s(Sum.inl x.1, Sum.inr x.2)) ?_ ?_ ?_
    · intro x _
      exact (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mpr (by simp)
    · intro x₁ _ x₂ _ h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact absurd h1 (by simp)
    · intro e he
      induction e using Sym2.ind with | _ u v
      have hadj : (completeBipartiteGraph W₁ W₂).Adj u v :=
        (completeBipartiteGraph W₁ W₂).mem_edgeFinset.mp he
      cases u with
      | inl a =>
        cases v with
        | inl _ => simp at hadj
        | inr b => exact ⟨(a, b), Finset.mem_univ _, rfl⟩
      | inr b =>
        cases v with
        | inl a => exact ⟨(a, b), Finset.mem_univ _, Sym2.eq_swap⟩
        | inr _ => simp at hadj
  simpa [Fintype.card_prod] using himg

/-- Rectilinear (straight-line) crossing-number lower bound for complete bipartite graphs
`K_{m, m}` (`8 ≤ m`): every straight-line drawing of `K_{m, m}` has at least `m ^ 4 / 256`
crossings. -/
public theorem crossingCount_completeBipartite_ge (m : ℕ) (hm : 8 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin m)).Adj]
    (D : StraightLineDrawing (Fin m ⊕ Fin m) (completeBipartiteGraph (Fin m) (Fin m))) :
    (m : ℝ) ^ 4 / 256 ≤ D.crossingCount := by
  have hn : 1 ≤ Fintype.card (Fin m ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hedge : (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card = m * m := by
    rw [edgeFinset_completeBipartiteGraph_card, Fintype.card_fin]
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have he : 4 * Fintype.card (Fin m ⊕ Fin m) ≤
      (completeBipartiteGraph (Fin m) (Fin m)).edgeFinset.card := by
    rw [hedge, hcard]; nlinarith only [hm]
  have hcr := crossingCount_ge_cube_div_sixtyfour_mul_sq D hn he
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [hedge, hcard] at hcr
  push_cast at hcr
  have heq : (m : ℝ) ^ 4 / 256 =
      ((m : ℝ) * m) ^ 3 / (64 * (2 * (m : ℝ)) ^ 2) := by
    field_simp [hm_pos.ne']
    ring
  rwa [← heq] at hcr

/-! ### Section 4: Szemerédi–Trotter incidence bound and `k`-rich lines -/

/-- An affine line in `ℝ²`, either non-vertical `y = slope * x + intercept` or
vertical `x = x₀`. -/
public inductive AffineLineR2 : Type
  | nonvert (slope intercept : ℝ)
  | vert (x₀ : ℝ)

/-- Incidence predicate for a point `(x, y)` lying on an affine line `ℓ`. -/
public def AffineLineR2.Contains (ℓ : AffineLineR2) (p : ℝ × ℝ) : Prop :=
  match ℓ with
  | .nonvert m c => p.2 = m * p.1 + c
  | .vert x₀ => p.1 = x₀

@[simp]
public theorem AffineLineR2.contains_nonvert_iff (m c : ℝ) (p : ℝ × ℝ) :
    (AffineLineR2.nonvert m c).Contains p ↔ p.2 = m * p.1 + c :=
  Iff.rfl

@[simp]
public theorem AffineLineR2.contains_vert_iff (x₀ : ℝ) (p : ℝ × ℝ) :
    (AffineLineR2.vert x₀).Contains p ↔ p.1 = x₀ :=
  Iff.rfl

open Classical in
/-- Number of point-line incidences between a finite point set `P` and a finite line set `L`. -/
public noncomputable def incidenceCount (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) : ℕ :=
  ((P ×ˢ L).filter fun pl => pl.2.Contains pl.1).card

/-- `incidenceCount P L` equals the sum over lines `ℓ ∈ L` of the number of points in `P` lying
on `ℓ`. -/
public theorem incidenceCount_eq_sum_lines (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    [∀ (ℓ : AffineLineR2) (p : ℝ × ℝ), Decidable (ℓ.Contains p)] :
    incidenceCount P L = ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card := by
  classical
  dsimp only [incidenceCount]
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp_rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

open Classical in
/-- The subset of lines in `L` containing at least `k` points of `P`. -/
public noncomputable def richLines (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    (k : ℕ) : Finset AffineLineR2 :=
  L.filter fun ℓ => k ≤ (P.filter fun p => ℓ.Contains p).card

/-- Membership characterization for `richLines`. -/
public theorem mem_richLines_iff (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) (k : ℕ)
    (ℓ : AffineLineR2) [DecidablePred ℓ.Contains] :
    ℓ ∈ richLines P L k ↔ ℓ ∈ L ∧ k ≤ (P.filter fun p => ℓ.Contains p).card := by
  classical
  dsimp only [richLines]
  rw [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  convert Iff.rfl

section IncidenceHelpers

private def affineLineCoord (ℓ : AffineLineR2) (p : ℝ × ℝ) : ℝ :=
  match ℓ with
  | .nonvert _ _ => p.1
  | .vert _ => p.2

private theorem eq_of_contains_of_affineLineCoord_eq {ℓ : AffineLineR2} {p q : ℝ × ℝ}
    (hp : ℓ.Contains p) (hq : ℓ.Contains q)
    (hc : affineLineCoord ℓ p = affineLineCoord ℓ q) : p = q := by
  cases ℓ with
  | nonvert m c =>
    dsimp only [AffineLineR2.Contains, affineLineCoord] at hp hq hc
    ext
    · exact hc
    · rw [hp, hq, hc]
  | vert x₀ =>
    dsimp only [AffineLineR2.Contains, affineLineCoord] at hp hq hc
    ext
    · rw [hp, hq]
    · exact hc

private theorem contains_convex_of_contains {ℓ : AffineLineR2} {a b : ℝ × ℝ}
    (ha : ℓ.Contains a) (hb : ℓ.Contains b) (t : ℝ) :
    ℓ.Contains ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  cases ℓ with
  | nonvert m c =>
    simp only [AffineLineR2.Contains] at ha hb ⊢
    rw [ha, hb]
    ring
  | vert x₀ =>
    simp only [AffineLineR2.Contains] at ha hb ⊢
    rw [ha, hb]
    ring

private theorem affineLineCoord_convex (ℓ : AffineLineR2) (a b : ℝ × ℝ) (t : ℝ) :
    affineLineCoord ℓ ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) =
      (1 - t) * affineLineCoord ℓ a + t * affineLineCoord ℓ b := by
  cases ℓ <;> dsimp only [affineLineCoord]

private theorem affineLine_eq_of_contains_two {ℓ₁ ℓ₂ : AffineLineR2} {a b : ℝ × ℝ}
    (hab : a ≠ b) (h1a : ℓ₁.Contains a) (h1b : ℓ₁.Contains b)
    (h2a : ℓ₂.Contains a) (h2b : ℓ₂.Contains b) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | nonvert m₁ c₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLineR2.Contains] at h1a h1b h2a h2b
      have hne_x : a.1 ≠ b.1 := by
        intro hx
        apply hab
        ext <;> [exact hx; rw [h1a, h1b, hx]]
      have hdiff : (m₁ - m₂) * (b.1 - a.1) = 0 := by linarith
      have hm : m₁ = m₂ := by
        rcases mul_eq_zero.mp hdiff with hm | hx
        · exact sub_eq_zero.mp hm
        · exact absurd (sub_eq_zero.mp hx).symm hne_x
      have hc : c₁ = c₂ := by rw [hm] at h1a; linarith
      rw [hm, hc]
    | vert x₂ =>
      simp only [AffineLineR2.Contains] at h1a h1b h2a h2b
      exfalso
      apply hab
      ext
      · rw [h2a, h2b]
      · rw [h1a, h1b, h2a, h2b]
  | vert x₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLineR2.Contains] at h1a h1b h2a h2b
      exfalso
      apply hab
      ext
      · rw [h1a, h1b]
      · rw [h2a, h2b, h1a, h1b]
    | vert x₂ =>
      simp only [AffineLineR2.Contains] at h1a h2a
      rw [← h1a, h2a]

private theorem openSeg_affineLineCoord_between {ℓ : AffineLineR2} {a b q : ℝ × ℝ}
    (ha : ℓ.Contains a) (hb : ℓ.Contains b)
    (hlt : affineLineCoord ℓ a < affineLineCoord ℓ b) (hq : q ∈ openSegment ℝ a b) :
    ℓ.Contains q ∧ affineLineCoord ℓ a < affineLineCoord ℓ q ∧
      affineLineCoord ℓ q < affineLineCoord ℓ b := by
  rcases mem_openSegment_prod_iff.mp hq with ⟨t, ht0, ht1, rfl⟩
  refine ⟨contains_convex_of_contains ha hb t, ?_, ?_⟩
  · rw [affineLineCoord_convex]
    nlinarith
  · rw [affineLineCoord_convex]
    nlinarith

open Classical in
private noncomputable def lineVerts (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) : Finset ↥P :=
  Finset.univ.filter fun u : ↥P => ℓ.Contains u.val

open Classical in
private theorem lineVerts_sorted_spec (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    ∃ g : Fin (lineVerts P ℓ).card → ↥P,
      (∀ i, g i ∈ lineVerts P ℓ) ∧ Function.Injective g ∧
      (∀ i j, i < j → affineLineCoord ℓ (g i).val < affineLineCoord ℓ (g j).val) ∧
      (∀ x ∈ lineVerts P ℓ, ∃ i, g i = x) :=
  sortedFinsetFun (lineVerts P ℓ) (fun u => affineLineCoord ℓ u.val) fun _ hu _ hv heq =>
    Subtype.ext (eq_of_contains_of_affineLineCoord_eq (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp hv).2 heq)

private noncomputable def lineSorted (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    Fin (lineVerts P ℓ).card → ↥P :=
  Classical.choose (lineVerts_sorted_spec P ℓ)

private noncomputable def lineSeg (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (i : Fin ((lineVerts P ℓ).card - 1)) : Sym2 ↥P :=
  s(lineSorted P ℓ ⟨i.val, by omega⟩, lineSorted P ℓ ⟨i.val + 1, by omega⟩)

open Classical in
private noncomputable def lineEdges (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) : Finset (Sym2 ↥P) :=
  Finset.univ.image (lineSeg P ℓ)

private theorem lineEdges_card_and_disjoint (P : Finset (ℝ × ℝ)) :
    (∀ ℓ, (lineEdges P ℓ).card = (lineVerts P ℓ).card - 1) ∧
    (∀ ℓ, (lineVerts P ℓ).card =
      (@Finset.filter _ (fun p => ℓ.Contains p) (Classical.decPred _) P).card) ∧
    (∀ ℓ₁ ℓ₂, ℓ₁ ≠ ℓ₂ → Disjoint (lineEdges P ℓ₁) (lineEdges P ℓ₂)) ∧
    (∀ ℓ u v, s(u, v) ∈ lineEdges P ℓ → u ≠ v) := by
  classical
  have hsp (ℓ : AffineLineR2) := Classical.choose_spec (lineVerts_sorted_spec P ℓ)
  have hseg_inj (ℓ : AffineLineR2) : Function.Injective (lineSeg P ℓ) := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val ((hsp ℓ).2.1 h1))
    · have hi1 := (hsp ℓ).2.2.1 ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      have hj1 := (hsp ℓ).2.2.1 ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))
      dsimp only [lineSorted] at h1 h2
      rw [h1, h2] at hi1
      linarith
  refine ⟨fun ℓ => by
      rw [lineEdges, Finset.card_image_of_injective _ (hseg_inj ℓ), Finset.card_univ,
        Fintype.card_fin],
    fun ℓ => Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => let ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp
        ⟨⟨p, hpP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, rfl⟩),
    fun ℓ₁ ℓ₂ hne => Finset.disjoint_left.mpr fun e he₁ he₂ => by
      rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨i₂, _, heq⟩
      let u := lineSorted P ℓ₁ ⟨i₁.val, by omega⟩
      let v := lineSorted P ℓ₁ ⟨i₁.val + 1, by omega⟩
      have huv : u ≠ v := fun h => by
        have := congrArg Fin.val ((hsp ℓ₁).2.1 h)
        dsimp only at this
        omega
      have hmem (ℓ : AffineLineR2) (i : Fin ((lineVerts P ℓ).card - 1)) :
          ∀ x ∈ lineSeg P ℓ i, ℓ.Contains x.val := fun x hx =>
        (Sym2.mem_iff.mp hx).elim (fun h => h ▸ (Finset.mem_filter.mp ((hsp ℓ).1 _)).2)
          (fun h => h ▸ (Finset.mem_filter.mp ((hsp ℓ).1 _)).2)
      exact hne (affineLine_eq_of_contains_two (fun h => huv (Subtype.ext h))
        (hmem ℓ₁ i₁ u (Sym2.mem_mk_left _ _)) (hmem ℓ₁ i₁ v (Sym2.mem_mk_right _ _))
        (hmem ℓ₂ i₂ u (heq.symm ▸ Sym2.mem_mk_left _ _))
        (hmem ℓ₂ i₂ v (heq.symm ▸ Sym2.mem_mk_right _ _))),
    fun ℓ u v he huv => by
      rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
      have h1 : lineSorted P ℓ ⟨i.val, by omega⟩ ≠ lineSorted P ℓ ⟨i.val + 1, by omega⟩ :=
        fun h => by
          have := congrArg Fin.val ((hsp ℓ).2.1 h)
          dsimp only at this
          omega
      rcases Sym2.eq_iff.mp hi with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> exact h1 (by rw [h1', h2', huv])⟩

private theorem lineSeg_openSeg_spec (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    (∀ (i : Fin ((lineVerts P ℓ).card - 1)) (q : ℝ × ℝ),
      q ∈ openSegment ℝ (lineSorted P ℓ ⟨i.val, by omega⟩).val
          (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val →
      ℓ.Contains q ∧
        affineLineCoord ℓ (lineSorted P ℓ ⟨i.val, by omega⟩).val < affineLineCoord ℓ q ∧
        affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val) ∧
    (∀ (u v w : ↥P), s(u, v) ∈ lineEdges P ℓ → w.val ∉ openSegment ℝ u.val v.val) ∧
    (∀ {q : ℝ × ℝ} (a b : Fin ((lineVerts P ℓ).card - 1)),
      affineLineCoord ℓ (lineSorted P ℓ ⟨a.val, by omega⟩).val < affineLineCoord ℓ q →
      affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨a.val + 1, by omega⟩).val →
      affineLineCoord ℓ (lineSorted P ℓ ⟨b.val, by omega⟩).val < affineLineCoord ℓ q →
      affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨b.val + 1, by omega⟩).val →
      a = b) := by
  classical
  have hsp := Classical.choose_spec (lineVerts_sorted_spec P ℓ)
  have hmono_le (i j : Fin (lineVerts P ℓ).card) (hij : i ≤ j) :
      affineLineCoord ℓ (lineSorted P ℓ i).val ≤ affineLineCoord ℓ (lineSorted P ℓ j).val :=
    (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => (hsp.2.2.1 i j h).le)
  have hopen (i : Fin ((lineVerts P ℓ).card - 1)) (q : ℝ × ℝ)
      (hq : q ∈ openSegment ℝ (lineSorted P ℓ ⟨i.val, by omega⟩).val
        (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val) :=
    openSeg_affineLineCoord_between (Finset.mem_filter.mp (hsp.1 _)).2
      (Finset.mem_filter.mp (hsp.1 _)).2
      (hsp.2.2.1 ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) hq
  refine ⟨hopen, fun u v w he hw => ?_, fun {q} a b halo hahi hblo hbhi => ?_⟩
  · rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
    have hq : w.val ∈ openSegment ℝ (lineSorted P ℓ ⟨i.val, by omega⟩).val
        (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val :=
      (Sym2.eq_iff.mp hi).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hw)
        (fun ⟨h1, h2⟩ => by rwa [openSegment_symm, h1, h2])
    rcases hopen i w.val hq with ⟨hw_c, hw_lo, hw_hi⟩
    rcases hsp.2.2.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_c⟩) with ⟨j, rfl⟩
    have hj_gt : i.val < j.val := not_le.mp fun h =>
      not_le.mpr hw_lo (hmono_le j ⟨i.val, by omega⟩ (Fin.mk_le_mk.mpr h))
    have hj_lt : j.val < i.val + 1 := not_le.mp fun h =>
      not_le.mpr hw_hi (hmono_le ⟨i.val + 1, by omega⟩ j (Fin.mk_le_mk.mpr h))
    omega
  · have hnot_lt {x y : Fin ((lineVerts P ℓ).card - 1)}
        (hx : affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨x.val + 1, by omega⟩).val)
        (hy : affineLineCoord ℓ (lineSorted P ℓ ⟨y.val, by omega⟩).val < affineLineCoord ℓ q) :
        ¬ x.val < y.val := fun hlt =>
      not_le.mpr (hy.trans hx) (hmono_le ⟨x.val + 1, by omega⟩ ⟨y.val, by omega⟩
        (Fin.mk_le_mk.mpr (by omega)))
    exact Fin.ext (le_antisymm (not_lt.mp (hnot_lt hbhi halo)) (not_lt.mp (hnot_lt hahi hblo)))

private theorem exists_lineGraph_of_incidence (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    ∃ (G : SimpleGraph ↥P) (_ : DecidableRel G.Adj) (D : StraightLineDrawing ↥P G),
      (incidenceCount P L : ℤ) - L.card ≤ G.edgeFinset.card ∧
      2 * D.crossingCount ≤ L.card * (L.card - 1) := by
  classical
  obtain ⟨hline_card, hlv_card, hdisj_lines, hE_nodiag⟩ := lineEdges_card_and_disjoint P
  let E : Finset (Sym2 ↥P) := L.biUnion (lineEdges P)
  let G : SimpleGraph ↥P := SimpleGraph.fromEdgeSet (E : Set (Sym2 ↥P))
  have hG_mem (e : Sym2 ↥P) : e ∈ G.edgeSet ↔ e ∈ E := by
    induction e using Sym2.ind with | _ u v
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    exact ⟨(·.1), fun h => ⟨h, let ⟨ℓ, _, hℓ⟩ := Finset.mem_biUnion.mp h; hE_nodiag ℓ u v hℓ⟩⟩
  have hG_sub (inst : Fintype ↑G.edgeSet) (e : Sym2 ↥P)
      (he : e ∈ @SimpleGraph.edgeFinset _ G inst) : e ∈ E :=
    (hG_mem e).mp ((@SimpleGraph.mem_edgeFinset _ G e inst).mp he)
  let D : StraightLineDrawing ↥P G := ⟨Subtype.val, Subtype.val_injective, fun u v w hadj => by
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases Finset.mem_biUnion.mp hadj.1 with ⟨ℓ, _, hℓ⟩
    exact (lineSeg_openSeg_spec P ℓ).2.1 u v w hℓ⟩
  have hedge_lb : (incidenceCount P L : ℤ) - L.card ≤ G.edgeFinset.card := by
    rw [show G.edgeFinset = E from Finset.ext fun e => by rw [SimpleGraph.mem_edgeFinset, hG_mem],
      Finset.card_biUnion fun _ _ _ _ hne => hdisj_lines _ _ hne,
      incidenceCount_eq_sum_lines, Finset.sum_congr rfl fun ℓ _ => (hlv_card ℓ).symm]
    push_cast
    have hs := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ L) =>
      show ((lineVerts P ℓ).card : ℤ) - 1 ≤ ((lineEdges P ℓ).card : ℤ) by rw [hline_card]; omega
    rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  let lineOfEdge (e : Sym2 ↥P) : AffineLineR2 :=
    if h : ∃ ℓ ∈ L, e ∈ lineEdges P ℓ then Classical.choose h else AffineLineR2.vert 0
  have hlineOf {e ℓ} (hℓ : ℓ ∈ L) (he : e ∈ lineEdges P ℓ) : lineOfEdge e = ℓ := by
    have hex : ∃ ℓ' ∈ L, e ∈ lineEdges P ℓ' := ⟨ℓ, hℓ, he⟩
    rw [show lineOfEdge e = Classical.choose hex from dite_eq_left hex]
    exact by_contra fun hne =>
      Finset.disjoint_left.mp (hdisj_lines _ _ hne) (Classical.choose_spec hex).2 he
  let pairLines (p : Sym2 (Sym2 ↥P)) : Finset AffineLineR2 := p.toFinset.image lineOfEdge
  have hpair_unpack {p : Sym2 (Sym2 ↥P)} (hp : p ∈ D.crossingPairs) :
      ∃ (ℓ₁ ℓ₂ : AffineLineR2) (q : ℝ × ℝ)
        (i₁ : Fin ((lineVerts P ℓ₁).card - 1)) (i₂ : Fin ((lineVerts P ℓ₂).card - 1)),
        ℓ₁ ∈ L ∧ ℓ₂ ∈ L ∧ ℓ₁ ≠ ℓ₂ ∧ p = s(lineSeg P ℓ₁ i₁, lineSeg P ℓ₂ i₂) ∧
        pairLines p = {ℓ₁, ℓ₂} ∧ ℓ₁.Contains q ∧ ℓ₂.Contains q ∧
        affineLineCoord ℓ₁ (lineSorted P ℓ₁ ⟨i₁.val, by omega⟩).val < affineLineCoord ℓ₁ q ∧
        affineLineCoord ℓ₁ q < affineLineCoord ℓ₁ (lineSorted P ℓ₁ ⟨i₁.val + 1, by omega⟩).val ∧
        affineLineCoord ℓ₂ (lineSorted P ℓ₂ ⟨i₂.val, by omega⟩).val < affineLineCoord ℓ₂ q ∧
        affineLineCoord ℓ₂ q < affineLineCoord ℓ₂ (lineSorted P ℓ₂ ⟨i₂.val + 1, by omega⟩).val := by
    induction p using Sym2.ind with | _ e₁ e₂
    have hmk := (StraightLineDrawing.mem_crossingPairs_mk D e₁ e₂).mp hp
    rcases Finset.mem_biUnion.mp (hG_sub _ _ hmk.1) with ⟨ℓ₁, h1L, he₁⟩
    rcases Finset.mem_biUnion.mp (hG_sub _ _ hmk.2.1) with ⟨ℓ₂, h2L, he₂⟩
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    rcases (StraightLineDrawing.crosses_mk D _ _ _ _).mp hmk.2.2.2 with ⟨q, hq₁, hq₂⟩
    rcases (lineSeg_openSeg_spec P ℓ₁).1 i₁ q hq₁ with ⟨hq1, h1lo, h1hi⟩
    rcases (lineSeg_openSeg_spec P ℓ₂).1 i₂ q hq₂ with ⟨hq2, h2lo, h2hi⟩
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h => by
      subst h
      exact hmk.2.2.1 (congrArg (lineSeg P ℓ₁)
        ((lineSeg_openSeg_spec P ℓ₁).2.2 i₁ i₂ h1lo h1hi h2lo h2hi))
    have hpl : pairLines s(lineSeg P ℓ₁ i₁, lineSeg P ℓ₂ i₂) = {ℓ₁, ℓ₂} := Finset.ext fun ℓ => by
      simp only [pairLines, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff,
        Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
        hlineOf h1L he₁, hlineOf h2L he₂, eq_comm]
    exact ⟨ℓ₁, ℓ₂, q, i₁, i₂, h1L, h2L, hℓ_ne, rfl, hpl, hq1, hq2, h1lo, h1hi, h2lo, h2hi⟩
  have hcr_ub : 2 * D.crossingCount ≤ L.card * (L.card - 1) := by
    have hcard_le : D.crossingPairs.card ≤ (L.powersetCard 2).card :=
      Finset.card_le_card_of_injOn pairLines
        (fun p hp => by
          rcases hpair_unpack hp with ⟨ℓ₁, ℓ₂, _, _, _, h1L, h2L, hne, _, hpl, _⟩
          exact hpl ▸ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset h1L (Finset.singleton_subset_iff.mpr h2L), Finset.card_pair hne⟩))
        (fun p hp p' hp' hpl => by
          rcases hpair_unpack hp with
            ⟨ℓ₁, ℓ₂, q, i₁, i₂, _, _, hne, rfl, hpl1, hq1, hq2, h1lo, h1hi, h2lo, h2hi⟩
          rcases hpair_unpack hp' with
            ⟨ℓ₁', ℓ₂', q', i₁', i₂', _, _, _, rfl, hpl2, hq1', hq2', h1'lo, h1'hi, h2'lo, h2'hi⟩
          have heq_set : ({ℓ₁, ℓ₂} : Finset AffineLineR2) = {ℓ₁', ℓ₂'} :=
            hpl1.symm.trans (hpl.trans hpl2)
          have hmem1 : ℓ₁ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2) := heq_set ▸ by simp
          have hmem2 : ℓ₂ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2) := heq_set ▸ by simp
          have hq_in {ℓ : AffineLineR2} (hℓ : ℓ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2)) :
              ℓ.Contains q' :=
            (Finset.mem_insert.mp hℓ).elim (· ▸ hq1') (fun h => Finset.mem_singleton.mp h ▸ hq2')
          obtain rfl : q = q' := by_contra fun hqq' =>
            hne (affineLine_eq_of_contains_two hqq' hq1 (hq_in hmem1) hq2 (hq_in hmem2))
          rcases Finset.mem_insert.mp hmem1 with rfl | h1'
          · obtain rfl : ℓ₂ = ℓ₂' := (Finset.mem_insert.mp hmem2).elim
              (fun h => absurd h.symm hne) Finset.mem_singleton.mp
            rw [(lineSeg_openSeg_spec P ℓ₁).2.2 i₁ i₁' h1lo h1hi h1'lo h1'hi,
              (lineSeg_openSeg_spec P ℓ₂).2.2 i₂ i₂' h2lo h2hi h2'lo h2'hi]
          · obtain rfl : ℓ₁ = ℓ₂' := Finset.mem_singleton.mp h1'
            obtain rfl : ℓ₂ = ℓ₁' := (Finset.mem_insert.mp hmem2).elim id
              (fun h => absurd (Finset.mem_singleton.mp h).symm hne)
            rw [(lineSeg_openSeg_spec P ℓ₁).2.2 i₁ i₂' h1lo h1hi h2'lo h2'hi,
              (lineSeg_openSeg_spec P ℓ₂).2.2 i₂ i₁' h2lo h2hi h1'lo h1'hi, Sym2.eq_swap])
    have hch := hcard_le.trans (by rw [Finset.card_powersetCard, Nat.choose_two_right])
    rw [StraightLineDrawing.crossingCount_eq_card]
    omega
  exact ⟨G, inferInstance, D, by convert hedge_lb, by convert hcr_ub⟩

end IncidenceHelpers

/-- Cube-form Szemerédi–Trotter incidence bound ([SzemerediTrotter1983], [Szekely1997]):
for any finite point set `P` and finite line set `L` in `ℝ²`,
`(I - |L| - 4|P|) ^ 3 ≤ 32 * |L| ^ 2 * |P| ^ 2`. -/
public theorem szemerediTrotter_incidences_le_cube (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 ≤
      32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
  rcases exists_lineGraph_of_incidence P L with ⟨G, _, D, hedge_lb, hcr_ub⟩
  have hn_eq : Fintype.card ↥P = P.card := Fintype.card_coe P
  have hedge_real : (incidenceCount P L : ℝ) - L.card ≤ G.edgeFinset.card := by
    exact_mod_cast hedge_lb
  have hcr_real : 2 * (D.crossingCount : ℝ) ≤ (L.card : ℝ) * ((L.card : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos L.card with hm0 | hm_pos
    · have h0 : D.crossingCount = 0 := by rw [hm0] at hcr_ub; omega
      simp [hm0, h0]
    · have := (by exact_mod_cast hcr_ub :
        2 * (D.crossingCount : ℝ) ≤ ((L.card * (L.card - 1) : ℕ) : ℝ))
      rwa [Nat.cast_mul, Nat.cast_sub hm_pos, Nat.cast_one] at this
  have hcr_sq : (D.crossingCount : ℝ) ≤ (L.card : ℝ) ^ 2 / 2 := by
    have hm_nn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    nlinarith only [hcr_real, hm_nn]
  by_cases h4 : 4 * P.card ≤ G.edgeFinset.card
  · have h4' : 4 * Fintype.card ↥P ≤ G.edgeFinset.card := by rwa [hn_eq]
    have hcube_nat := D.cube_le_sixtyfour_mul_sq_mul_crossingCount h4'
    rw [hn_eq] at hcube_nat
    have hcube : (G.edgeFinset.card : ℝ) ^ 3 ≤ 64 * (P.card : ℝ) ^ 2 * D.crossingCount := by
      exact_mod_cast hcube_nat
    have hrhs_le : 64 * (P.card : ℝ) ^ 2 * D.crossingCount ≤
        32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
      have hp_nn : 0 ≤ (P.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith only [hcr_sq, hp_nn]
    have hdiff_le : (incidenceCount P L : ℝ) - L.card - 4 * P.card ≤ G.edgeFinset.card := by
      have hp_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      linarith only [hedge_real, hp_nn]
    by_cases hnn : 0 ≤ (incidenceCount P L : ℝ) - L.card - 4 * P.card
    · exact le_trans (pow_le_pow_left₀ hnn hdiff_le 3) (le_trans hcube hrhs_le)
    · exact le_trans (Odd.pow_nonpos (by decide) (not_le.mp hnn).le)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
  · have hlt : (G.edgeFinset.card : ℝ) ≤ 4 * P.card := by
      exact_mod_cast (not_le.mp h4).le
    have hneg : (incidenceCount P L : ℝ) - L.card - 4 * P.card ≤ 0 := by
      linarith only [hedge_real, hlt]
    exact le_trans (Odd.pow_nonpos (by decide) hneg)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))

/-- Szemerédi–Trotter point–line incidence theorem ([SzemerediTrotter1983], [Szekely1997]):
`I(P, L) ≤ 32 ^ (1 / 3) * |L| ^ (2 / 3) * |P| ^ (2 / 3) + 4 |P| + |L|`. -/
public theorem szemerediTrotter_incidences_le (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    (incidenceCount P L : ℝ) ≤
      (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * P.card + L.card := by
  by_cases hpos : 0 ≤ (incidenceCount P L : ℝ) - L.card - 4 * P.card
  · have hcube := szemerediTrotter_incidences_le_cube P L
    have hrpow := Real.rpow_le_rpow (pow_nonneg hpos 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : (((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3) ^ (1 / 3 : ℝ) =
        (incidenceCount P L : ℝ) - L.card - 4 * P.card := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hpos (by decide)
    have hm_nn : (0 : ℝ) ≤ L.card := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hrhs : (32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) =
        (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _),
        Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast (L.card : ℝ) 2, ← Real.rpow_natCast (P.card : ℝ) 2,
        ← Real.rpow_mul hm_nn, ← Real.rpow_mul hn_nn]
      norm_num
    rw [hlhs, hrhs] at hrpow
    linarith only [hrpow]
  · have hneg := (not_le.mp hpos).le
    have hterm : 0 ≤
        (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith only [hneg, hterm]

/-- Szemerédi–Trotter `k`-rich lines bound (`2 ≤ k`): the number of lines in `L` incident to
at least `k` points of `P` is at most `256 * |P| ^ 2 / (k - 1) ^ 3 + 8 * |P| / (k - 1)`. -/
public theorem richLines_card_le (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    {k : ℕ} (hk : 2 ≤ k) :
    ((richLines P L k).card : ℝ) ≤
      256 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 + 8 * (P.card : ℝ) / ((k : ℝ) - 1) := by
  classical
  let L' := richLines P L k
  have hinc_lb : k * L'.card ≤ incidenceCount P L' := by
    rw [incidenceCount_eq_sum_lines]
    have hterm : ∀ ℓ ∈ L', k ≤ (P.filter fun p => ℓ.Contains p).card := fun ℓ hℓ =>
      ((mem_richLines_iff P L k ℓ).mp hℓ).2
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hs
    exact hs
  have hinc_real : (k : ℝ) * L'.card ≤ incidenceCount P L' := by exact_mod_cast hinc_lb
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith only [hk]
  have hn_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  by_cases hm_le : (L'.card : ℝ) ≤ 8 * (P.card : ℝ) / ((k : ℝ) - 1)
  · exact le_trans hm_le (le_add_of_nonneg_of_le
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hk1_pos.le 3)) le_rfl)
  · have hm_gt : 8 * (P.card : ℝ) / ((k : ℝ) - 1) < L'.card := not_le.mp hm_le
    have hm_pos : (0 : ℝ) < L'.card :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) hn_nn) hk1_pos.le) hm_gt
    have h4n_lt : 4 * (P.card : ℝ) < (((k : ℝ) - 1) / 2) * L'.card := by
      have hmul := (div_lt_iff₀ hk1_pos).mp hm_gt
      linarith only [hmul]
    have hdiff_lb : (((k : ℝ) - 1) / 2) * L'.card ≤
        (incidenceCount P L' : ℝ) - L'.card - 4 * P.card := by
      linarith only [hinc_real, h4n_lt]
    have hdiff_nn : 0 ≤ (((k : ℝ) - 1) / 2) * L'.card :=
      mul_nonneg (div_nonneg hk1_pos.le (by norm_num)) hm_pos.le
    have hpow := le_trans (pow_le_pow_left₀ hdiff_nn hdiff_lb 3)
      (szemerediTrotter_incidences_le_cube P L')
    have hpoly : ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 3 ≤
        256 * (P.card : ℝ) ^ 2 * (L'.card : ℝ) ^ 2 := by
      have heq : ((((k : ℝ) - 1) / 2) * (L'.card : ℝ)) ^ 3 =
          ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 3 / 8 := by ring
      linarith only [hpow, heq]
    have hm_bound : (L'.card : ℝ) ≤ 256 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hk1_pos 3)]
      have hm2_pos : (0 : ℝ) < (L'.card : ℝ) ^ 2 := pow_pos hm_pos 2
      have hmul : (L'.card : ℝ) * ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 2 ≤
          256 * (P.card : ℝ) ^ 2 * (L'.card : ℝ) ^ 2 := by
        have heq : (L'.card : ℝ) * ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 2 =
            ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 3 := by ring
        rwa [heq]
      exact le_of_mul_le_mul_right hmul hm2_pos
    exact le_trans hm_bound (le_add_of_le_of_nonneg le_rfl
      (div_nonneg (mul_nonneg (by norm_num) hn_nn) hk1_pos.le))

/-! ### Section 5: Elekes sum–product lower bound -/

private theorem elekes_poly_contradiction {N₀ u n m I : ℝ}
    (hN₀ : 0 < N₀) (hu : 7 < u) (hn_nn : 0 ≤ n) (hNu : u ^ 2 ≤ (51 / 50 : ℝ) * N₀)
    (hn : n < (9 / 64 : ℝ) * u ^ 5) (hm : m = N₀ * u ^ 2) (hI : N₀ * u ^ 4 ≤ I)
    (hst : (I - m - 4 * n) ^ 3 ≤ 32 * m ^ 2 * n ^ 2) : False := by
  have hu_pos : 0 < u := lt_trans (by norm_num) hu
  have h4n_bound : 4 * n ≤ (459 / 800 : ℝ) * N₀ * u ^ 3 := by
    have h4 : 4 * n ≤ (9 / 16 : ℝ) * u ^ 2 * u ^ 3 := by
      calc 4 * n ≤ 4 * ((9 / 64 : ℝ) * u ^ 5) := mul_le_mul_of_nonneg_left hn.le (by norm_num)
        _ = (9 / 16 : ℝ) * u ^ 2 * u ^ 3 := by ring
    calc 4 * n ≤ (9 / 16 : ℝ) * u ^ 2 * u ^ 3 := h4
      _ ≤ (9 / 16 : ℝ) * ((51 / 50 : ℝ) * N₀) * u ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNu (by norm_num))
            (pow_nonneg hu_pos.le 3)
      _ = (459 / 800 : ℝ) * N₀ * u ^ 3 := by ring
  have hdiff_quad : (7 / 8 : ℝ) * u ^ 2 ≤ u ^ 2 - (459 / 800 : ℝ) * u - 1 := by
    have ha : (241 / 800 : ℝ) < (1 / 8 : ℝ) * u - 459 / 800 := by linarith only [hu]
    have hmul : (241 / 800 : ℝ) * 7 < ((1 / 8 : ℝ) * u - 459 / 800) * u :=
      mul_lt_mul ha hu.le (by norm_num) (by linarith only [ha])
    have h1 : (1 : ℝ) ≤ (241 / 800 : ℝ) * 7 := by norm_num
    have hq : 0 ≤ ((1 / 8 : ℝ) * u - 459 / 800) * u - 1 := sub_nonneg.mpr (h1.trans hmul.le)
    have hid : u ^ 2 - (459 / 800 : ℝ) * u - 1 - (7 / 8 : ℝ) * u ^ 2 =
        ((1 / 8 : ℝ) * u - 459 / 800) * u - 1 := by ring
    exact sub_nonneg.mp (hid.symm ▸ hq)
  have hdiff_lb : (7 / 8 : ℝ) * N₀ * u ^ 4 ≤ I - m - 4 * n := by
    have hmul := mul_le_mul_of_nonneg_left hdiff_quad (mul_nonneg hN₀.le (sq_nonneg u))
    calc (7 / 8 : ℝ) * N₀ * u ^ 4
        = N₀ * u ^ 2 * ((7 / 8 : ℝ) * u ^ 2) := by ring
      _ ≤ N₀ * u ^ 2 * (u ^ 2 - (459 / 800 : ℝ) * u - 1) := hmul
      _ = N₀ * u ^ 4 - N₀ * u ^ 2 - (459 / 800 : ℝ) * N₀ * u ^ 3 := by ring
      _ ≤ I - m - 4 * n := sub_le_sub (sub_le_sub hI hm.le) h4n_bound
  have hlhs_pow : (343 / 512 : ℝ) * (N₀ ^ 3 * u ^ 12) ≤ (I - m - 4 * n) ^ 3 := by
    have hp := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) hN₀.le) (pow_nonneg hu_pos.le 4)) hdiff_lb 3
    rwa [show ((7 / 8 : ℝ) * N₀ * u ^ 4) ^ 3 = (343 / 512 : ℝ) * (N₀ ^ 3 * u ^ 12) by ring] at hp
  have hn2_lt : n ^ 2 < ((9 / 64 : ℝ) * u ^ 5) ^ 2 := pow_lt_pow_left₀ hn hn_nn (by decide)
  have hm2_pos : 0 < 32 * m ^ 2 := by
    rw [hm]; exact mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hN₀ (sq_pos_of_pos hu_pos)))
  have hrhs1 : 32 * m ^ 2 * n ^ 2 < 32 * (N₀ * u ^ 2) ^ 2 * ((9 / 64 : ℝ) * u ^ 5) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hn2_lt hm2_pos
    rw [hm] at hmul ⊢
    exact hmul
  have hrhs2 : 32 * (N₀ * u ^ 2) ^ 2 * ((9 / 64 : ℝ) * u ^ 5) ^ 2 =
      ((81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12)) * u ^ 2 := by ring
  have hrhs3 : ((81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12)) * u ^ 2 ≤
      ((81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12)) * ((51 / 50 : ℝ) * N₀) :=
    mul_le_mul_of_nonneg_left hNu
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg N₀) (pow_nonneg hu_pos.le 12)))
  have hrhs4 : ((81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12)) * ((51 / 50 : ℝ) * N₀) =
      (4131 / 6400 : ℝ) * (N₀ ^ 3 * u ^ 12) := by ring
  have hgap : (4131 / 6400 : ℝ) * (N₀ ^ 3 * u ^ 12) < (343 / 512 : ℝ) * (N₀ ^ 3 * u ^ 12) :=
    mul_lt_mul_of_pos_right (by norm_num) (mul_pos (pow_pos hN₀ 3) (pow_pos hu_pos 12))
  exact lt_irrefl _ (hlhs_pow.trans_lt (hst.trans_lt
    (((hrhs1.trans_eq hrhs2).trans_le hrhs3).trans_eq hrhs4 |>.trans hgap)))

/-- Elekes's sum–product theorem ([Elekes1997]): for every finite set `A : Finset ℝ`,
`(3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card`. -/
public theorem elekes_sum_product_ge (A : Finset ℝ) :
    (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  classical
  let N := A.card
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨a₀, ha₀⟩)
  let M : ℝ := ((max (A + A).card (A * A).card : ℕ) : ℝ)
  have hadd_le_M : ((A + A).card : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left _ _)
  have hmul_le_M : ((A * A).card : ℝ) ≤ M := Nat.cast_le.mpr (le_max_right _ _)
  have hN_le_M : (N : ℝ) ≤ M := by
    have hsub : A.image (fun x => a₀ + x) ⊆ A + A := fun _ hy =>
      let ⟨_, hx, h⟩ := Finset.mem_image.mp hy
      h ▸ Finset.add_mem_add ha₀ hx
    have hcard := (Finset.card_image_of_injective A (add_right_injective a₀)).symm.trans_le
      (Finset.card_le_card hsub)
    exact (Nat.cast_le.mpr hcard).trans hadd_le_M
  let t : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_rpos _
  have ht4 : t ^ 4 = N := by
    dsimp only [t]
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hN_rpos.le (by decide)
  have ht5 : t ^ 5 = (N : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast t 5, ← Real.rpow_mul hN_rpos.le]
    norm_num
  by_cases hN50 : N ≤ 50
  · have ht4_le : t ^ 4 ≤ (8 / 3 : ℝ) ^ 4 := by
      have h50 : (50 : ℝ) ≤ (8 / 3 : ℝ) ^ 4 := by norm_num
      rw [ht4]
      cast_linarith only [hN50, h50]
    have ht_le : t ≤ 8 / 3 := le_of_pow_le_pow_left₀ (by decide) (by norm_num) ht4_le
    rw [← ht5, show t ^ 5 = t * t ^ 4 by ring, ht4]
    nlinarith only [ht_le, hN_le_M, hN_rpos]
  · have hN51 : 51 ≤ N := by omega
    by_contra hlt
    have hM_lt : M < (3 / 8 : ℝ) * t ^ 5 := ht5.symm ▸ by exact_mod_cast (not_le.mp hlt)
    let A₀ := A.erase 0
    have hA₀_ge : N - 1 ≤ A₀.card := Finset.pred_card_le_card_erase
    let P : Finset (ℝ × ℝ) := (A + A) ×ˢ (A * A)
    let lineFn (p : ℝ × ℝ) : AffineLineR2 := AffineLineR2.nonvert p.1 (-(p.1 * p.2))
    let L : Finset AffineLineR2 := (A₀ ×ˢ A).image lineFn
    have hline_inj : Set.InjOn lineFn ↑(A₀ ×ˢ A) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have ha₁_ne : a₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp h1).1).1
      rcases AffineLineR2.nonvert.injEq .. |>.mp heq with ⟨rfl, hb⟩
      exact Prod.ext rfl (mul_left_cancel₀ ha₁_ne (neg_inj.mp hb))
    let Φ (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × AffineLineR2 :=
      ((x.2.1 + x.2.2, x.1 * x.2.2), lineFn (x.1, x.2.1))
    have hinc_lb : A₀.card * (N * N) ≤ incidenceCount P L := by
      rw [← Finset.card_product (s := A) (t := A), ← Finset.card_product (s := A₀)]
      refine Finset.card_le_card_of_injOn Φ (fun ⟨a, b, c⟩ hx => ?_)
        (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq => ?_)
      · rcases Finset.mem_product.mp hx with ⟨ha, hbc⟩
        rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.add_mem_add hb hc,
            Finset.mul_mem_mul (Finset.erase_subset 0 A ha) hc⟩,
           Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩, ?_⟩)
        simp only [Φ, lineFn, AffineLineR2.contains_nonvert_iff]
        ring
      · rcases Finset.mem_product.mp h1 with ⟨ha₁, hbc₁⟩
        rcases Finset.mem_product.mp h2 with ⟨ha₂, hbc₂⟩
        rcases Prod.ext_iff.mp heq with ⟨hp, hline⟩
        rcases Prod.ext_iff.mp (hline_inj
          (Finset.mem_product.mpr ⟨ha₁, (Finset.mem_product.mp hbc₁).1⟩)
          (Finset.mem_product.mpr ⟨ha₂, (Finset.mem_product.mp hbc₂).1⟩) hline) with ⟨rfl, rfl⟩
        exact Prod.ext rfl (Prod.ext rfl (add_left_cancel (Prod.ext_iff.mp hp).1))
    have hu2 : (t ^ 2) ^ 2 = N := (show (t ^ 2) ^ 2 = t ^ 4 by ring).trans ht4
    have hu_gt7 : 7 < t ^ 2 := by
      have h7 : (7 : ℝ) ^ 2 < (N : ℝ) := by cast_linarith only [hN51]
      nlinarith only [h7, hu2, sq_pos_of_pos ht_pos]
    have hNu : (t ^ 2) ^ 2 ≤ (51 / 50 : ℝ) * (A₀.card : ℝ) := by
      have h50 : 50 * N ≤ 51 * A₀.card := by omega
      rw [hu2]
      cast_linarith only [h50]
    have hn_lt : (P.card : ℝ) < (9 / 64 : ℝ) * (t ^ 2) ^ 5 := by
      have hn_le : (P.card : ℝ) ≤ M ^ 2 := by
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul hadd_le_M hmul_le_M (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hM2_lt := pow_lt_pow_left₀ hM_lt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
      exact hn_le.trans_lt (by rwa [show ((3 / 8 : ℝ) * t ^ 5) ^ 2 = (9 / 64 : ℝ) * (t ^ 2) ^ 5 by
        ring] at hM2_lt)
    have hI_ge : (A₀.card : ℝ) * (t ^ 2) ^ 4 ≤ incidenceCount P L := by
      have h : (A₀.card : ℝ) * ((N : ℝ) * (N : ℝ)) ≤ incidenceCount P L := by exact_mod_cast hinc_lb
      rw [← hu2] at h
      linarith only [h, show (A₀.card : ℝ) * ((t ^ 2) ^ 2 * (t ^ 2) ^ 2) =
        (A₀.card : ℝ) * (t ^ 2) ^ 4 by ring]
    exact elekes_poly_contradiction (Nat.cast_pos.mpr (by omega)) hu_gt7 (Nat.cast_nonneg _) hNu
      hn_lt (by rw [Finset.card_image_of_injOn hline_inj, Finset.card_product, Nat.cast_mul, hu2])
      hI_ge (szemerediTrotter_incidences_le_cube P L)

end Cslib.Incidence
