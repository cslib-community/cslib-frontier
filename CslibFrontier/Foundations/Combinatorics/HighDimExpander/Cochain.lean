/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.HighDimExpander.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Non-abelian 1-cochains, cocycles, coboundaries, and defect weights on pure complexes

Foundational definitions for non-abelian `Γ`-valued `1`-cochains (`C¹(X; Γ)`), `1`-cocycles
(`Z¹(X; Γ)`), `1`-coboundaries (`B¹(X; Γ)`), edge Hamming distance (`dist_X`), triangle defect
weight (`wt_X(δφ)`), distance to coboundaries (`dist_X(φ, B¹)`), coboundary expansion
(`HasCoboundaryExpansion`), and induced link cochain averages on a weighted pure simplicial
complex `W`.

All definitions work for an arbitrary group `Γ` (finite or infinite, abelian or non-abelian).

## Main definitions

* `Cslib.HighDimExpander.Cochain1`: antisymmetric edge labeling `φ : α → α → Γ` with
  `φ v u = (φ u v)⁻¹` on all edges `{u, v} ∈ X.level 2`.
* `Cslib.HighDimExpander.Cochain1.coboundary`: the coboundary `δ g` given by `(g u)⁻¹ * g v`.
* `Cslib.HighDimExpander.Cochain1.IsFlatTriangle`, `IsCocycle`, `IsCoboundary`.
* `Cslib.HighDimExpander.WeightedPureComplex.cochainDist`: `μ_2`-weight of edges where `φ₁ ≠ φ₂`.
* `Cslib.HighDimExpander.WeightedPureComplex.defectWeight`: `μ_3`-weight of bad triangles.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist`: infimum distance to `B¹(X; Γ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.HasCoboundaryExpansion`: `β * dist(φ, B¹) ≤ wt(δφ)`.
* `Cslib.HighDimExpander.WeightedPureComplex.edgeDefect`, `vertexStarDefect`, `vertexLinkDefect`.

## Main results

* `Cslib.HighDimExpander.Cochain1.isFlatTriangle_of_triple`: permutation invariance of triangle
  cocycle flatness `φ(u, v) * φ(v, w) * φ(w, u) = 1`.
* `Cslib.HighDimExpander.WeightedPureComplex.coboundaryDist_attained`: existence of an exact
  nearest coboundary `g : α → Γ` attaining `coboundaryDist W φ`.
* `Cslib.HighDimExpander.WeightedPureComplex.sum_edgeDefect_eq`,
  `sum_vertexStarDefect_eq`, `sum_vertexLinkDefect_eq`: marginal identities averaging to `wt(δφ)`.
-/

@[expose] public section

namespace Cslib.HighDimExpander

open Finset
open scoped BigOperators

section TriangleGroupAlgebra

/-- In any group, `a * b * c = 1` is preserved by cyclic shift `(a, b, c) ↦ (b, c, a)`. -/
theorem mul_mul_eq_one_cyc {Γ : Type*} [Group Γ] {a b c : Γ} (h : a * b * c = 1) :
    b * c * a = 1 := by
  have h1 : a⁻¹ * (a * b * c) * a = a⁻¹ * 1 * a := by rw [h]
  simpa only [mul_assoc, inv_mul_cancel_left, mul_one, inv_mul_cancel] using h1

/-- In any group, `a * b * c = 1` implies the reversed inverse product `c⁻¹ * b⁻¹ * a⁻¹ = 1`. -/
theorem mul_mul_eq_one_rev {Γ : Type*} [Group Γ] {a b c : Γ} (h : a * b * c = 1) :
    c⁻¹ * b⁻¹ * a⁻¹ = 1 := by
  have h1 : (a * b * c)⁻¹ = (1 : Γ)⁻¹ := congrArg Inv.inv h
  simpa only [mul_inv_rev, mul_assoc, inv_one] using h1

end TriangleGroupAlgebra

/-- A non-abelian `1`-cochain `φ ∈ C¹(X; Γ)` on a pure simplicial complex `X`, given by a
function `val : α → α → Γ` satisfying `val v u = (val u v)⁻¹` on every edge `{u, v} ∈ X(2)`. -/
structure Cochain1 {α : Type*} [DecidableEq α] {d : ℕ} (X : PureComplex α d)
    (Γ : Type*) [Group Γ] where
  /-- Oriented edge assignment `φ(u, v) ∈ Γ`. -/
  val : α → α → Γ
  /-- Antisymmetry `φ(v, u) = φ(u, v)⁻¹` on every unoriented edge `{u, v} ∈ X.level 2`. -/
  inv_symm : ∀ {u v : α}, ({u, v} : Finset α) ∈ X.level 2 → val v u = (val u v)⁻¹

namespace Cochain1

variable {α : Type*} [DecidableEq α] {d : ℕ} {X : PureComplex α d} {Γ : Type*} [Group Γ]

/-- If `{u, v} ∈ X.level 2`, then `u ≠ v`. -/
theorem ne_of_mem_level_two {u v : α} (h : ({u, v} : Finset α) ∈ X.level 2) : u ≠ v := by
  intro heq
  subst heq
  have hc := (PureComplex.mem_level.mp h).2
  rw [pair_eq_singleton, card_singleton] at hc
  omega

/-- If `{u, v, w} ∈ X.level 3`, the vertices are pairwise distinct and all three edges lie in
`X.level 2`. -/
theorem edges_of_mem_level_three {u v w : α} (h : ({u, v, w} : Finset α) ∈ X.level 3) :
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      ({u, v} : Finset α) ∈ X.level 2 ∧
      ({v, w} : Finset α) ∈ X.level 2 ∧
      ({w, u} : Finset α) ∈ X.level 2 := by
  obtain ⟨hf, hc⟩ := PureComplex.mem_level.mp h
  have huv : u ≠ v := by
    intro heq; subst heq
    have : ({u, u, w} : Finset α) = {u, w} := by ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [this] at hc; have := card_le_two (a := u) (b := w); omega
  have hvw : v ≠ w := by
    intro heq; subst heq
    have : ({u, v, v} : Finset α) = {u, v} := by ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [this] at hc; have := card_le_two (a := u) (b := v); omega
  have huw : u ≠ w := by
    intro heq; subst heq
    have : ({u, v, u} : Finset α) = {u, v} := by ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [this] at hc; have := card_le_two (a := u) (b := v); omega
  have mk : ∀ a b : α, a ≠ b → ({a, b} : Finset α) ⊆ {u, v, w} →
      ({a, b} : Finset α) ∈ X.level 2 := fun a b hab hsub =>
    PureComplex.mem_level.mpr ⟨X.down_closed hf hsub, card_pair hab⟩
  refine ⟨huv, hvw, huw,
    mk u v huv (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto),
    mk v w hvw (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto),
    mk w u huw.symm (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)⟩

/-- Helper lemma on equality of oriented edge values across the two orientations. -/
theorem val_eq_iff_swap {φ₁ φ₂ : Cochain1 X Γ} {u v : α}
    (he : ({u, v} : Finset α) ∈ X.level 2) :
    φ₁.val u v = φ₂.val u v ↔ φ₁.val v u = φ₂.val v u := by
  rw [φ₁.inv_symm he, φ₂.inv_symm he, inv_inj]

/-- The `1`-coboundary `δ_X g ∈ C¹(X; Γ)` defined by `(δ_X g)(u, v) = g(u)⁻¹ * g(v)`. -/
def coboundary (X : PureComplex α d) (g : α → Γ) : Cochain1 X Γ where
  val u v := (g u)⁻¹ * g v
  inv_symm _ := by simp only [mul_inv_rev, inv_inv]

/-- The trivial `1`-cochain assigning `1` to every oriented edge. -/
def trivial (X : PureComplex α d) : Cochain1 X Γ :=
  coboundary X (fun _ => 1)

/-- `IsFlatTriangle φ t` means `φ(u, v) * φ(v, w) * φ(w, u) = 1` for every presentation
`t = {u, v, w}` of a triangle `t ∈ X.level 3`. -/
def IsFlatTriangle (φ : Cochain1 X Γ) (t : Finset α) : Prop :=
  ∀ u v w : α, t = {u, v, w} → u ≠ v → v ≠ w → u ≠ w →
    φ.val u v * φ.val v w * φ.val w u = 1

/-- Permutation invariance: checking a single ordered triple `(u, v, w)` suffices for
`IsFlatTriangle φ {u, v, w}`. -/
theorem isFlatTriangle_of_triple (φ : Cochain1 X Γ) {u v w : α}
    (ht : ({u, v, w} : Finset α) ∈ X.level 3)
    (hflat : φ.val u v * φ.val v w * φ.val w u = 1) :
    φ.IsFlatTriangle {u, v, w} := by
  obtain ⟨_, _, _, huv, hvw, hwu⟩ := edges_of_mem_level_three ht
  have hvu : ({v, u} : Finset α) ∈ X.level 2 := by rwa [pair_comm]
  have hwv : ({w, v} : Finset α) ∈ X.level 2 := by rwa [pair_comm]
  have huw : ({u, w} : Finset α) ∈ X.level 2 := by rwa [pair_comm]
  have hcyc1 := mul_mul_eq_one_cyc hflat
  have hcyc2 := mul_mul_eq_one_cyc hcyc1
  have hrev0 : φ.val u w * φ.val w v * φ.val v u = 1 := by
    rw [φ.inv_symm hwu, φ.inv_symm hvw, φ.inv_symm huv]; exact mul_mul_eq_one_rev hflat
  have hrev1 := mul_mul_eq_one_cyc hrev0
  have hrev2 := mul_mul_eq_one_cyc hrev1
  intro a b c heq hab hbc hac
  have hmem : ∀ x ∈ ({a, b, c} : Finset α), x = u ∨ x = v ∨ x = w := fun x hx => by
    have : x ∈ ({u, v, w} : Finset α) := heq ▸ hx
    simpa only [mem_insert, mem_singleton] using this
  have ha := hmem a (by simp)
  have hb := hmem b (by simp)
  have hc := hmem c (by simp)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first | contradiction | assumption

/-- Exact equivalence between `IsFlatTriangle` and the product for a given ordering. -/
theorem isFlatTriangle_iff_triple (φ : Cochain1 X Γ) {u v w : α}
    (ht : ({u, v, w} : Finset α) ∈ X.level 3) :
    φ.IsFlatTriangle {u, v, w} ↔ φ.val u v * φ.val v w * φ.val w u = 1 := by
  obtain ⟨huv, hvw, huw, _⟩ := edges_of_mem_level_three ht
  exact ⟨fun h => h u v w rfl huv hvw huw, φ.isFlatTriangle_of_triple ht⟩

/-- Predicate for `1`-cocycles (`Z¹(X; Γ)`): all triangles of `X` are flat. -/
def IsCocycle (φ : Cochain1 X Γ) : Prop :=
  ∀ t ∈ X.level 3, φ.IsFlatTriangle t

/-- Predicate for `1`-coboundaries (`B¹(X; Γ)`): agrees on all edges with some `δ_X g`. -/
def IsCoboundary (φ : Cochain1 X Γ) : Prop :=
  ∃ g : α → Γ, ∀ {u v : α}, ({u, v} : Finset α) ∈ X.level 2 → φ.val u v = (g u)⁻¹ * g v

/-- Equivalence between left-inverse coboundary `g(u)⁻¹ * g(v)` and right-inverse
`h(u) * h(v)⁻¹`. -/
theorem isCoboundary_iff_mul_inv (φ : Cochain1 X Γ) :
    φ.IsCoboundary ↔
      ∃ h : α → Γ,
        ∀ {u v : α}, ({u, v} : Finset α) ∈ X.level 2 → φ.val u v = h u * (h v)⁻¹ := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨fun v => (g v)⁻¹, fun h => by rw [hg h, inv_inv]⟩
  · rintro ⟨h, hh⟩
    exact ⟨fun v => (h v)⁻¹, fun he => by rw [hh he, inv_inv]⟩

/-- Every coboundary is a cocycle (`B¹(X; Γ) ⊆ Z¹(X; Γ)`). -/
theorem isCoboundary_isCocycle {φ : Cochain1 X Γ} (h : φ.IsCoboundary) : φ.IsCocycle := by
  obtain ⟨g, hg⟩ := h
  intro t ht u v w heq huv hvw huw
  subst heq
  obtain ⟨_, _, _, h1, h2, h3⟩ := edges_of_mem_level_three ht
  rw [hg h1, hg h2, hg h3]
  calc (g u)⁻¹ * g v * ((g v)⁻¹ * g w) * ((g w)⁻¹ * g u)
      = (g u)⁻¹ * (g v * (g v)⁻¹) * (g w * (g w)⁻¹) * g u := by simp only [mul_assoc]
    _ = 1 := by simp only [mul_inv_cancel, mul_one, inv_mul_cancel]

/-- Restrict a `1`-cochain `φ` on `X` to the link complex `X.link r τ hτ`. -/
def restrictLink (φ : Cochain1 X Γ) {r : ℕ} {τ : Finset α} (hτ : τ ∈ X.level r) :
    Cochain1 (X.link r τ hτ) Γ where
  val := φ.val
  inv_symm he := φ.inv_symm (X.linkLevel_subset_level τ 2 he)

/-- Unoriented disagreement set between two `1`-cochains. -/
noncomputable def diffEdges (φ₁ φ₂ : Cochain1 X Γ) : Finset (Finset α) := by
  classical
  exact X.level 2 |>.filter fun e => ∃ u v, e = {u, v} ∧ φ₁.val u v ≠ φ₂.val u v

/-- Membership characterization for `diffEdges` independent of orientation. -/
theorem mem_diffEdges_pair {φ₁ φ₂ : Cochain1 X Γ} {u v : α}
    (he : ({u, v} : Finset α) ∈ X.level 2) :
    ({u, v} : Finset α) ∈ φ₁.diffEdges φ₂ ↔ φ₁.val u v ≠ φ₂.val u v := by
  classical
  simp only [diffEdges, mem_filter]
  constructor
  · rintro ⟨_, a, b, heq, hne⟩
    have ha : a ∈ ({u, v} : Finset α) := heq ▸ mem_insert_self a {b}
    have hb : b ∈ ({u, v} : Finset α) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
    have hab : a ≠ b := ne_of_mem_level_two (heq ▸ he)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hne
    · exact (val_eq_iff_swap he).not.mpr hne
    · exact (hab rfl).elim
  · intro hne
    exact ⟨he, u, v, rfl, hne⟩

/-- `Finset` of bad (non-flat) triangles of `φ` in `X.level 3`. -/
noncomputable def badTriangles (φ : Cochain1 X Γ) : Finset (Finset α) := by
  classical
  exact (X.level 3).filter (fun t => ¬ φ.IsFlatTriangle t)

/-- A triangle `t ∈ X.level 3` lies in `badTriangles φ` iff `¬ φ.IsFlatTriangle t`. -/
theorem mem_badTriangles {φ : Cochain1 X Γ} {t : Finset α} :
    t ∈ φ.badTriangles ↔ t ∈ X.level 3 ∧ ¬ φ.IsFlatTriangle t := by
  classical
  simp only [badTriangles, mem_filter]

/-- Unfolding `diffEdges` restricted to a vertex link `X_v` against `δ_{X_v}(φ(v, ·))`. -/
theorem mem_badTriangles_insert_iff (φ : Cochain1 X Γ) {v u w : α}
    (hvuw : ({v, u, w} : Finset α) ∈ X.level 3) :
    ({v, u, w} : Finset α) ∈ φ.badTriangles ↔ φ.val u w ≠ (φ.val v u)⁻¹ * φ.val v w := by
  rw [mem_badTriangles]
  simp only [hvuw, true_and, isFlatTriangle_iff_triple φ hvuw]
  obtain ⟨_, _, hvw, _, _, hwv⟩ := edges_of_mem_level_three hvuw
  have hvw_mem : ({v, w} : Finset α) ∈ X.level 2 := by rwa [pair_comm]
  rw [φ.inv_symm hvw_mem]
  constructor <;> intro h hbad
  · apply h
    rw [hbad]
    simp only [mul_inv_cancel_left, mul_inv_cancel]
  · apply h
    have h1 := congrArg (fun x => (φ.val v u)⁻¹ * x * φ.val v w) hbad
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, mul_inv_cancel_right]
      using h1

/-- Replacing the edge `(u, w)` with `γ` preserves antisymmetry. -/
def flipEdge (φ : Cochain1 X Γ) (u w : α) (huw : u ≠ w) (γ : Γ) : Cochain1 X Γ where
  val a b :=
    if a = u ∧ b = w then γ
    else if a = w ∧ b = u then γ⁻¹
    else φ.val a b
  inv_symm {a b} hab := by
    by_cases h1 : b = u ∧ a = w
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, huw.symm, false_and, inv_inv]
    · by_cases h2 : b = w ∧ a = u
      · simp only [h2.1, h2.2, and_self, ↓reduceIte, huw, and_false]
      · have hn1 : ¬ (a = u ∧ b = w) := fun h => h2 ⟨h.2, h.1⟩
        have hn2 : ¬ (a = w ∧ b = u) := fun h => h1 ⟨h.2, h.1⟩
        simp only [h1, h2, hn1, hn2, ↓reduceIte]
        exact φ.inv_symm hab

/-- Replacing all edges incident to vertex `v` by `g' : α → Γ` (`φ'(v, u) = g' u`). -/
def updateStar (φ : Cochain1 X Γ) (v : α) (g' : α → Γ) : Cochain1 X Γ where
  val a b :=
    if a = v ∧ b ≠ v then g' b
    else if b = v ∧ a ≠ v then (g' a)⁻¹
    else φ.val a b
  inv_symm {a b} hab := by
    have hne : a ≠ b := ne_of_mem_level_two hab
    by_cases ha : a = v
    · subst ha
      simp only [hne.symm, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte,
        not_true_eq_false]
    · by_cases hb : b = v
      · subst hb
        simp only [hne, ne_eq, not_false_eq_true, and_true, false_and, ↓reduceIte, inv_inv]
      · simp only [ha, hb, false_and, ↓reduceIte]
        exact φ.inv_symm hab

/-- Triangle inequality on `diffEdges`. -/
theorem diffEdges_triangle (φ₁ φ₂ φ₃ : Cochain1 X Γ) :
    φ₁.diffEdges φ₃ ⊆ φ₁.diffEdges φ₂ ∪ φ₂.diffEdges φ₃ := by
  intro e he
  classical
  have h1 := mem_filter.mp he
  obtain ⟨heL, u, v, rfl, hne⟩ := h1
  by_cases h12 : φ₁.val u v = φ₂.val u v
  · exact mem_union_right _ ((mem_diffEdges_pair heL).mpr (by rwa [← h12]))
  · exact mem_union_left _ ((mem_diffEdges_pair heL).mpr h12)

end Cochain1

namespace WeightedPureComplex

variable {α : Type*} [DecidableEq α] {d : ℕ} {Γ : Type*} [Group Γ]

/-- Edge Hamming distance `dist_X(φ₁, φ₂) = μ_2({e ∈ X(2) : φ₁(e) ≠ φ₂(e)})`. -/
noncomputable def cochainDist (W : WeightedPureComplex α d)
    (φ₁ φ₂ : Cochain1 W.complex Γ) : ℝ :=
  ∑ e ∈ φ₁.diffEdges φ₂, W.weight 2 e

/-- Total defect weight `wt_X(δφ) = μ_3(badTriangles φ)`. -/
noncomputable def defectWeight (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) : ℝ :=
  ∑ t ∈ φ.badTriangles, W.weight 3 t

/-- Nonnegativity of `cochainDist`. -/
theorem cochainDist_nonneg (W : WeightedPureComplex α d) (φ₁ φ₂ : Cochain1 W.complex Γ) :
    0 ≤ W.cochainDist φ₁ φ₂ :=
  sum_nonneg fun e _ => W.weight_nonneg 2 e

/-- `cochainDist` is bounded above by `1` (`2 ≤ d`). -/
theorem cochainDist_le_one (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    (φ₁ φ₂ : Cochain1 W.complex Γ) :
    W.cochainDist φ₁ φ₂ ≤ 1 := by
  have hsub : φ₁.diffEdges φ₂ ⊆ W.complex.level 2 := by
    classical exact filter_subset _ _
  calc W.cochainDist φ₁ φ₂
      ≤ ∑ e ∈ W.complex.level 2, W.weight 2 e :=
        sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => W.weight_nonneg 2 e
    _ = 1 := W.sum_weight_eq_one hd

/-- Triangle inequality for `cochainDist`. -/
theorem cochainDist_triangle (W : WeightedPureComplex α d)
    (φ₁ φ₂ φ₃ : Cochain1 W.complex Γ) :
    W.cochainDist φ₁ φ₃ ≤ W.cochainDist φ₁ φ₂ + W.cochainDist φ₂ φ₃ := by
  have h1 := sum_le_sum_of_subset_of_nonneg (Cochain1.diffEdges_triangle φ₁ φ₂ φ₃)
    fun e _ _ => W.weight_nonneg 2 e
  have h2 : ∑ e ∈ φ₁.diffEdges φ₂ ∪ φ₂.diffEdges φ₃, W.weight 2 e ≤
      ∑ e ∈ φ₁.diffEdges φ₂, W.weight 2 e + ∑ e ∈ φ₂.diffEdges φ₃, W.weight 2 e := by
    have hu := sum_union_inter (s₁ := φ₁.diffEdges φ₂) (s₂ := φ₂.diffEdges φ₃) (f := W.weight 2)
    have hnn : 0 ≤ ∑ e ∈ φ₁.diffEdges φ₂ ∩ φ₂.diffEdges φ₃, W.weight 2 e :=
      sum_nonneg fun e _ => W.weight_nonneg 2 e
    linarith
  exact h1.trans h2

/-- Symmetry of `cochainDist`. -/
theorem cochainDist_comm (W : WeightedPureComplex α d) (φ₁ φ₂ : Cochain1 W.complex Γ) :
    W.cochainDist φ₁ φ₂ = W.cochainDist φ₂ φ₁ := by
  classical
  refine sum_congr ?_ fun _ _ => rfl
  ext e; simp only [Cochain1.diffEdges, mem_filter, ne_comm]

/-- `cochainDist φ φ = 0`. -/
theorem cochainDist_self (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    W.cochainDist φ φ = 0 := by
  classical
  have hem : φ.diffEdges φ = ∅ := by
    ext e; simp only [Cochain1.diffEdges, mem_filter, notMem_empty, iff_false, not_and]
    rintro _ ⟨u, v, _, hne⟩; exact hne rfl
  rw [cochainDist, hem, sum_empty]

/-- Full support gives `cochainDist φ₁ φ₂ = 0 ↔ φ₁ = φ₂` on all edges of `X.level 2`. -/
theorem cochainDist_eq_zero_iff (W : WeightedPureComplex α d)
    (φ₁ φ₂ : Cochain1 W.complex Γ) :
    W.cochainDist φ₁ φ₂ = 0 ↔
      ∀ {u v : α}, ({u, v} : Finset α) ∈ W.complex.level 2 → φ₁.val u v = φ₂.val u v := by
  classical
  constructor
  · intro h0 u v he
    by_contra hne
    have hmem : ({u, v} : Finset α) ∈ φ₁.diffEdges φ₂ := (Cochain1.mem_diffEdges_pair he).mpr hne
    have hle : W.weight 2 {u, v} ≤ W.cochainDist φ₁ φ₂ :=
      single_le_sum (fun e _ => W.weight_nonneg 2 e) hmem
    linarith [W.weight_pos he]
  · intro heq
    refine sum_eq_zero fun e he => ?_
    obtain ⟨heL, u, v, rfl, hne⟩ := mem_filter.mp he
    exact (hne (heq heL)).elim

/-- Nonnegativity of `defectWeight`. -/
theorem defectWeight_nonneg (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    0 ≤ W.defectWeight φ :=
  sum_nonneg fun t _ => W.weight_nonneg 3 t

/-- Full support gives `defectWeight φ = 0 ↔ φ.IsCocycle`. -/
theorem defectWeight_eq_zero_iff (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    W.defectWeight φ = 0 ↔ φ.IsCocycle := by
  classical
  constructor
  · intro h0 t ht
    by_contra hbad
    have hmem : t ∈ φ.badTriangles := (Cochain1.mem_badTriangles).mpr ⟨ht, hbad⟩
    have hle : W.weight 3 t ≤ W.defectWeight φ :=
      single_le_sum (fun s _ => W.weight_nonneg 3 s) hmem
    linarith [W.weight_pos ht]
  · intro hcoc
    exact sum_eq_zero fun t ht =>
      ((Cochain1.mem_badTriangles.mp ht).2 (hcoc t (Cochain1.mem_badTriangles.mp ht).1)).elim

/-- Distance from `φ` to the set of coboundaries `B¹(X; Γ)`. -/
noncomputable def coboundaryDist (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) : ℝ :=
  sInf {r : ℝ | ∃ g : α → Γ, r = W.cochainDist φ (Cochain1.coboundary W.complex g)}

/-- Finiteness-based attainment: there exists `g : α → Γ` achieving `coboundaryDist W φ`. -/
theorem coboundaryDist_attained (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) :
    ∃ g : α → Γ, W.coboundaryDist φ = W.cochainDist φ (Cochain1.coboundary W.complex g) := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ g : α → Γ, r = W.cochainDist φ (Cochain1.coboundary W.complex g)}
  let img := (W.complex.level 2).powerset.image (fun E => ∑ e ∈ E, W.weight 2 e)
  let F := img.filter (fun r => r ∈ S)
  have hFne : F.Nonempty := by
    refine ⟨W.cochainDist φ (Cochain1.coboundary W.complex (fun _ => 1)),
      mem_filter.mpr ⟨mem_image.mpr ⟨φ.diffEdges _,
        mem_powerset.mpr (filter_subset _ _), rfl⟩, fun _ => 1, rfl⟩⟩
  have hSsub : ∀ r ∈ S, r ∈ F := by
    rintro r ⟨g, rfl⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨φ.diffEdges _,
      mem_powerset.mpr (filter_subset _ _), rfl⟩, g, rfl⟩
  let m := F.min' hFne
  have hmS : m ∈ S := (mem_filter.mp (F.min'_mem hFne)).2
  have hmle : ∀ r ∈ S, m ≤ r := fun r hr => F.min'_le r (hSsub r hr)
  have heq : sInf S = m := le_antisymm (csInf_le ⟨m, hmle⟩ hmS) (le_csInf ⟨m, hmS⟩ hmle)
  obtain ⟨g, hg⟩ := hmS
  exact ⟨g, heq.trans hg⟩

/-- `coboundaryDist W φ ≤ W.cochainDist φ (δ g)` for every `g : α → Γ`. -/
theorem coboundaryDist_le (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (g : α → Γ) :
    W.coboundaryDist φ ≤ W.cochainDist φ (Cochain1.coboundary W.complex g) := by
  refine csInf_le ⟨0, ?_⟩ ⟨g, rfl⟩
  rintro r ⟨h, rfl⟩
  exact W.cochainDist_nonneg φ _

/-- Nonnegativity of `coboundaryDist`. -/
theorem coboundaryDist_nonneg (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    0 ≤ W.coboundaryDist φ := by
  obtain ⟨g, hg⟩ := W.coboundaryDist_attained φ
  rw [hg]; exact W.cochainDist_nonneg φ _

/-- `coboundaryDist W φ = 0 ↔ φ.IsCoboundary`. -/
theorem coboundaryDist_eq_zero_iff (W : WeightedPureComplex α d)
    (φ : Cochain1 W.complex Γ) :
    W.coboundaryDist φ = 0 ↔ φ.IsCoboundary := by
  constructor
  · intro h0
    obtain ⟨g, hg⟩ := W.coboundaryDist_attained φ
    rw [h0] at hg
    exact ⟨g, (W.cochainDist_eq_zero_iff φ _).mp hg.symm⟩
  · rintro ⟨g, hg⟩
    have hle := W.coboundaryDist_le φ g
    have h0 : W.cochainDist φ (Cochain1.coboundary W.complex g) = 0 :=
      (W.cochainDist_eq_zero_iff φ _).mpr hg
    linarith [W.coboundaryDist_nonneg φ]

/-- Upper bound `coboundaryDist W φ ≤ 1` when `2 ≤ d`. -/
theorem coboundaryDist_le_one (W : WeightedPureComplex α d) (hd : 2 ≤ d)
    (φ : Cochain1 W.complex Γ) : W.coboundaryDist φ ≤ 1 :=
  (W.coboundaryDist_le φ (fun _ => 1)).trans (W.cochainDist_le_one hd φ _)

/-- Non-abelian `1`-coboundary expansion at least `β`: `β * dist(φ, B¹) ≤ wt(δφ)` for all
`φ ∈ C¹(X; Γ)`. Equivalent to `inf_{φ ∉ B¹} wt(δφ) / dist(φ, B¹) ≥ β`. -/
def HasCoboundaryExpansion (W : WeightedPureComplex α d) (Γ : Type*) [Group Γ]
    (β : ℝ) : Prop :=
  ∀ φ : Cochain1 W.complex Γ, β * W.coboundaryDist φ ≤ W.defectWeight φ

/-- Quotient equivalence for `HasCoboundaryExpansion`. -/
theorem hasCoboundaryExpansion_iff_ratio (W : WeightedPureComplex α d) (Γ : Type*) [Group Γ]
    (β : ℝ) :
    W.HasCoboundaryExpansion Γ β ↔
      ∀ φ : Cochain1 W.complex Γ, ¬ φ.IsCoboundary →
        β ≤ W.defectWeight φ / W.coboundaryDist φ := by
  constructor
  · intro h φ hnb
    have hpos : 0 < W.coboundaryDist φ :=
      lt_of_le_of_ne (W.coboundaryDist_nonneg φ)
        (fun heq => hnb ((W.coboundaryDist_eq_zero_iff φ).mp heq.symm))
    exact (le_div_iff₀ hpos).mpr (h φ)
  · intro h φ
    by_cases hb : φ.IsCoboundary
    · rw [(W.coboundaryDist_eq_zero_iff φ).mpr hb, mul_zero]
      exact W.defectWeight_nonneg φ
    · have hpos : 0 < W.coboundaryDist φ :=
        lt_of_le_of_ne (W.coboundaryDist_nonneg φ)
          (fun heq => hb ((W.coboundaryDist_eq_zero_iff φ).mp heq.symm))
      exact (le_div_iff₀ hpos).mp (h φ hb)

/-- Local triangle defect rate `ρ_φ(e) = Pr_{z ∼ μ_{e,1}}[e ∪ {z} ∈ T_bad(φ)]` around an edge
`e ∈ X.level 2`. -/
noncomputable def edgeDefect (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (e : Finset α) : ℝ :=
  ∑ z ∈ W.complex.linkLevel e 1,
    W.condWeight 2 e 1 z * (if e ∪ z ∈ φ.badTriangles then (1 : ℝ) else 0)

/-- Vertex-star defect rate `μ_v(φ) = Pr_{e ∼ μ_{{v}, 2}}[{v} ∪ e ∈ T_bad(φ)]`. -/
noncomputable def vertexStarDefect (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : ℝ :=
  ∑ e ∈ W.complex.linkLevel {v} 2,
    W.condWeight 1 {v} 2 e * (if {v} ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0)

/-- Vertex-link defect rate `ν_v(φ) = Pr_{t ∼ μ_{{v}, 3}}[t ∈ T_bad(φ)]`. -/
noncomputable def vertexLinkDefect (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : ℝ :=
  ∑ t ∈ W.complex.linkLevel {v} 3,
    W.condWeight 1 {v} 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0)

/-- Nonnegativity of `edgeDefect`, `vertexStarDefect`, and `vertexLinkDefect`. -/
theorem edgeDefect_nonneg (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) (e : Finset α) :
    0 ≤ W.edgeDefect φ e :=
  sum_nonneg fun z _ => mul_nonneg (W.condWeight_nonneg 2 e 1 z) (by split_ifs <;> norm_num)

/-- Upper bound `edgeDefect ≤ 1` for `e ∈ X.level 2` (`3 ≤ d`). -/
theorem edgeDefect_le_one (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {e : Finset α} (he : e ∈ W.complex.level 2) :
    W.edgeDefect φ e ≤ 1 := by
  calc W.edgeDefect φ e
      ≤ ∑ z ∈ W.complex.linkLevel e 1, W.condWeight 2 e 1 z :=
        sum_le_sum fun z _ => mul_le_of_le_one_right (W.condWeight_nonneg 2 e 1 z)
          (by split_ifs <;> norm_num)
    _ = 1 := W.sum_condWeight_eq_one (r := 2) (t := 1) hd he

/-- Nonnegativity of `vertexStarDefect`. -/
theorem vertexStarDefect_nonneg (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : 0 ≤ W.vertexStarDefect φ v :=
  sum_nonneg fun e _ => mul_nonneg (W.condWeight_nonneg 1 {v} 2 e) (by split_ifs <;> norm_num)

/-- Nonnegativity of `vertexLinkDefect`. -/
theorem vertexLinkDefect_nonneg (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ)
    (v : α) : 0 ≤ W.vertexLinkDefect φ v :=
  sum_nonneg fun t _ => mul_nonneg (W.condWeight_nonneg 1 {v} 3 t) (by split_ifs <;> norm_num)

/-- Rewriting `defectWeight` as a weighted indicator sum over `X.level 3`. -/
theorem defectWeight_eq_sum_ind (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    W.defectWeight φ =
      ∑ t ∈ W.complex.level 3, W.weight 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0) := by
  unfold defectWeight
  have hsub : φ.badTriangles ⊆ W.complex.level 3 := by classical exact filter_subset _ _
  have h1 : ∑ t ∈ W.complex.level 3, W.weight 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0) =
      ∑ t ∈ W.complex.level 3, if t ∈ φ.badTriangles then W.weight 3 t else 0 :=
    sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [h1, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]

/-- Average of `edgeDefect` over `X.level 2` equals `defectWeight W φ`. -/
theorem sum_edgeDefect_eq (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    ∑ e ∈ W.complex.level 2, W.weight 2 e * W.edgeDefect φ e = W.defectWeight φ := by
  unfold edgeDefect
  rw [W.sum_chain_rule_union (r := 2) (t := 1)
    (fun t => if t ∈ φ.badTriangles then (1 : ℝ) else 0), ← W.defectWeight_eq_sum_ind φ]

/-- Average of `vertexStarDefect` over `X.level 1` equals `defectWeight W φ`. -/
theorem sum_vertexStarDefect_eq (W : WeightedPureComplex α d) (φ : Cochain1 W.complex Γ) :
    ∑ s ∈ W.complex.level 1, W.weight 1 s *
      (∑ e ∈ W.complex.linkLevel s 2,
        W.condWeight 1 s 2 e * (if s ∪ e ∈ φ.badTriangles then (1 : ℝ) else 0)) =
      W.defectWeight φ := by
  rw [W.sum_chain_rule_union (r := 1) (t := 2)
    (fun t => if t ∈ φ.badTriangles then (1 : ℝ) else 0), ← W.defectWeight_eq_sum_ind φ]

/-- Average of `vertexLinkDefect` over `X.level 1` equals `defectWeight W φ` (`4 ≤ d`). -/
theorem sum_vertexLinkDefect_eq (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    (φ : Cochain1 W.complex Γ) :
    ∑ s ∈ W.complex.level 1, W.weight 1 s *
      (∑ t ∈ W.complex.linkLevel s 3,
        W.condWeight 1 s 3 t * (if t ∈ φ.badTriangles then (1 : ℝ) else 0)) =
      W.defectWeight φ := by
  rw [W.sum_marginal_link (r := 1) (t := 3) hd
    (fun t => if t ∈ φ.badTriangles then (1 : ℝ) else 0), ← W.defectWeight_eq_sum_ind φ]

private theorem sum_condWeight_ind_eq_link_sum (W : WeightedPureComplex α d) {k : ℕ}
    (hk : 1 + k ≤ d) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1)
    (P : Finset α → Prop) [DecidablePred P] (S : Finset (Finset α))
    (hset : S = (W.complex.linkLevel {v} k).filter P) :
    ∑ x ∈ W.complex.linkLevel {v} k, W.condWeight 1 {v} k x * (if P x then (1 : ℝ) else 0) =
      ∑ x ∈ S, (W.link 1 {v} hv).weight k x := by
  rw [hset, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [W.link_weight_eq hv hk]
  split_ifs <;> simp

/-- Link identity: `μ_v(φ) = dist_{X_v}(φ|_{X_v}, δ_{X_v}(φ(v, ·)))`. -/
theorem vertexStarDefect_eq_link_cochainDist (W : WeightedPureComplex α d) (hd : 3 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) :
    W.vertexStarDefect φ v =
      (W.link 1 {v} hv).cochainDist (φ.restrictLink hv)
        (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ.val v u)) := by
  unfold vertexStarDefect cochainDist
  have hset : (φ.restrictLink hv).diffEdges
        (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ.val v u)) =
      (W.complex.linkLevel {v} 2).filter (fun e => {v} ∪ e ∈ φ.badTriangles) := by
    ext e
    by_cases he : e ∈ W.complex.linkLevel {v} 2
    · obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (PureComplex.mem_linkLevel.mp he).2.2.2
      have hdisj := (PureComplex.mem_linkLevel.mp he).2.1
      have hvuw_f : ({v, u, w} : Finset α) ∈ W.complex.faces := by
        simpa only [union_comm, insert_eq, union_assoc] using
          (PureComplex.mem_linkLevel.mp he).2.2.1
      have hcard : ({v, u, w} : Finset α).card = 3 := by
        have h1 : ({v} : Finset α) ∪ {u, w} = {v, u, w} := by
          ext x; simp only [mem_union, mem_singleton, mem_insert]
        rw [← h1, card_union_of_disjoint hdisj.symm, card_singleton, card_pair huw]
      have hvuw : ({v, u, w} : Finset α) ∈ W.complex.level 3 :=
        PureComplex.mem_level.mpr ⟨hvuw_f, hcard⟩
      have hpair : ({v} : Finset α) ∪ {u, w} = {v, u, w} := by
        ext x; simp only [mem_union, mem_singleton, mem_insert]
      rw [Cochain1.mem_diffEdges_pair (X := W.complex.link 1 {v} hv) he,
        mem_filter, hpair]
      simp only [he, true_and, Cochain1.restrictLink, Cochain1.coboundary]
      exact (φ.mem_badTriangles_insert_iff hvuw).symm
    · have hL : e ∉ (φ.restrictLink hv).diffEdges
          (Cochain1.coboundary (W.complex.link 1 {v} hv) (fun u => φ.val v u)) := by
        intro hm; classical exact he (mem_filter.mp hm).1
      have hR : e ∉ (W.complex.linkLevel {v} 2).filter
          (fun e => {v} ∪ e ∈ φ.badTriangles) := fun hm => he (mem_filter.mp hm).1
      simp only [hL, hR]
  exact W.sum_condWeight_ind_eq_link_sum (k := 2) hd hv
    (fun e => {v} ∪ e ∈ φ.badTriangles) _ hset

/-- Link identity: `ν_v(φ) = wt_{X_v}(δ(φ|_{X_v}))`. -/
theorem vertexLinkDefect_eq_link_defectWeight (W : WeightedPureComplex α d) (hd : 4 ≤ d)
    (φ : Cochain1 W.complex Γ) {v : α} (hv : ({v} : Finset α) ∈ W.complex.level 1) :
    W.vertexLinkDefect φ v = (W.link 1 {v} hv).defectWeight (φ.restrictLink hv) := by
  unfold vertexLinkDefect defectWeight
  have hset : (φ.restrictLink hv).badTriangles =
      (W.complex.linkLevel {v} 3).filter (fun t => t ∈ φ.badTriangles) := by
    ext t
    rw [mem_filter, Cochain1.mem_badTriangles, Cochain1.mem_badTriangles]
    change t ∈ W.complex.linkLevel {v} 3 ∧ ¬ (φ.restrictLink hv).IsFlatTriangle t ↔
      t ∈ W.complex.linkLevel {v} 3 ∧ (t ∈ W.complex.level 3 ∧ ¬ φ.IsFlatTriangle t)
    constructor
    · rintro ⟨ht, hnf⟩; exact ⟨ht, W.complex.linkLevel_subset_level _ 3 ht, hnf⟩
    · rintro ⟨ht, _, hnf⟩; exact ⟨ht, hnf⟩
  exact W.sum_condWeight_ind_eq_link_sum (k := 3) hd hv
    (fun t => t ∈ φ.badTriangles) _ hset

end WeightedPureComplex

end Cslib.HighDimExpander
