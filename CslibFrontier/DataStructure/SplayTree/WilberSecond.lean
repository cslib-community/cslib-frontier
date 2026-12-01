/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberFirst

/-!
# Arboral Satisfaction, Independent Rectangles, and Wilber's Second Lower Bound

This module proves Wilber's second lower bound (the **Funnel Bound**, [Wilber1989]) on the cost of
every binary search tree execution serving an access sequence `xs`, via the geometric
arboral-satisfaction and independent-rectangles framework of
[DemaineHarmonIaconoKanePatrascu2009].

## Proof architecture

1. **Arboral satisfaction of BST executions (`ArborallySatisfied`, `executionPoints`,
   `arborallySatisfied_executionPoints`):** Any `TouchedExecution` on `xs` induces the 2D execution
   point set `E = {(k, i) | k ∈ touchedAt i} ⊆ α × Fin xs.length` of size `|E| = e.cost`,
   containing all access points `X = {(xs[i], i)}`. Using `topNode` and `UntouchedPreserved`, every
   pair of points in `E` not sharing a row or column spans a closed axis-aligned box containing a
   third point of `E`.

2. **Independent rectangles lower bound (`Rect`, `IndependentRects`, `card_independentRects_le`):**
   A finite set `I` of non-degenerate rectangles is independent over `X` if every `R ∈ I` has both
   defining point-corners in `X`, contains no other point of `X`, and no two distinct rectangles
   in `I` have any of the four geometric corners of one in the strict open interior of the other.
   By induction on `|E \ X|` (inserting one extra point `r ∈ E \ X` at a time and splitting the
   rectangles containing `r` into quadrant sub-rectangles while bounding the killed rectangles via
   a non-crossing bipartite graph lemma and order-duality `αᵒᵈ`), every arborally satisfied
   superset `E ⊇ X` satisfies `I.card ≤ 12 * (E \ X).card`.

3. **Wilber's Second Lower Bound (`funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`,
   `wilberSecond_le_twelve_mul_cost`, `wilberSecond_le_twelve_mul_stepCost`):** For each access
   `j`, `funnelOf xs j` scans backward from `j - 1` down to the previous access of `xs[j]`,
   recording keys that strictly tighten the open interval `(lo, hi)` around `xs[j]`, and
   `funnelAlter xs j` counts left/right alternations in this funnel. Each alternating pair
   maps injectively to an unsatisfied rectangle of `accessPoints xs`, and the resulting collection
   satisfies `IndependentRects`, yielding `wilberSecond xs ≤ 12 * (e.cost - xs.length)` and hence
   `wilberSecond xs ≤ 12 * e.touchedCost ≤ 12 * e.stepCost`.

## Main definitions

* `inBox`, `ArborallySatisfied`, `executionPoints`, `accessPoints`: 2D execution point sets and
  the arboral satisfaction predicate.
* `Rect`, `IndependentRects`: axis-aligned rectangles spanned by point pairs and the independent
  unsatisfied rectangles predicate.
* `funnelScan`, `funnelOf`, `funnelAlter`, `wilberSecond`: backward funnel scan, per-access
  funnel alternations, and Wilber's second lower bound.

## Main results

* `arborallySatisfied_executionPoints`: every `TouchedExecution` yields an arborally satisfied
  point set of size `e.cost` containing `accessPoints xs`.
* `card_independentRects_le`: `I.card ≤ 12 * (E \ X).card` for any arborally satisfied `E ⊇ X`
  and `IndependentRects X I`.
* `wilberSecond_le_twelve_mul_cost_sub`, `wilberSecond_le_twelve_mul_cost`,
  `wilberSecond_le_twelve_mul_touchedCost`, `wilberSecond_le_twelve_mul_stepCost`:
  **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for all touched-subtree and
  pointer-and-rotation BST executions.

## References

* [Wilber1989] Robert Wilber, *Lower Bounds for Accessing Binary Search Trees with Rotations*,
  SIAM Journal on Computing 18(1), 56–67, 1989 (cited at topic level; journal full text not
  inspected).
* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

open Cslib.DataStructure.SearchTree (elements Ordered)

/-! ### Arboral Satisfaction of BST Executions -/

section ArboralSatisfaction

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Point `r` lies in the closed axis-aligned bounding box of `p` and `q`. -/
@[expose] def inBox (p q r : α × β) : Prop :=
  min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2

private theorem inBox_comm (p q r : α × β) : inBox p q r ↔ inBox q p r := by
  simp only [inBox, min_comm, max_comm]

/-- A finite 2D point set `E` is **arborally satisfied** ([DemaineHarmonIaconoKanePatrascu2009])
if every pair of points in `E` with distinct `x`- and `y`-coordinates spans a closed bounding box
containing a third point of `E`. -/
@[expose] def ArborallySatisfied (E : Finset (α × β)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p.1 ≠ q.1 → p.2 ≠ q.2 → ∃ r ∈ E, inBox p q r ∧ r ≠ p ∧ r ≠ q

/-- The 2D access point set `{(xs[i], i) | i : Fin xs.length}`. -/
@[expose] def accessPoints (xs : List α) : Finset (α × Fin xs.length) :=
  Finset.univ.image fun i : Fin xs.length => (xs[i], i)

theorem card_accessPoints (xs : List α) : (accessPoints xs).card = xs.length := by
  rw [accessPoints, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]

/-- The 2D execution point set `{(k, i) | k ∈ e.touchedAt i}` of a `TouchedExecution`. -/
@[expose] def executionPoints {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) : Finset (α × Fin xs.length) :=
  Finset.univ.biUnion fun i : Fin xs.length => (e.touchedAt i).image (·, i)

theorem mem_executionPoints {t : BinaryTree α} {xs : List α} (e : TouchedExecution t xs)
    (k : α) (i : Fin xs.length) :
    (k, i) ∈ executionPoints e ↔ k ∈ e.touchedAt i := by
  simp only [executionPoints, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Prod.mk.injEq]
  exact ⟨fun ⟨j, a, ha, hka, hji⟩ => hka ▸ hji ▸ ha, fun hk => ⟨i, k, hk, rfl, rfl⟩⟩

theorem accessPoints_subset_executionPoints {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) :
    accessPoints xs ⊆ executionPoints e := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact (mem_executionPoints e xs[i] i).mpr (e.step_spec i).2

theorem card_executionPoints {t : BinaryTree α} {xs : List α} (e : TouchedExecution t xs) :
    (executionPoints e).card = e.cost := by
  rw [e.cost_eq_sum, executionPoints, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpi hpj
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hpi
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hpj
    exact hij (Prod.mk.inj h2).2.symm

private theorem subtreeAt_treeAt_eq_of_not_touched {t : BinaryTree α} {xs : List α}
    (e : TouchedExecution t xs) {u : α} (hu : u ∈ elements t)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (hnot : ∀ j : Fin xs.length, a ≤ j.val → j.val < b → u ∉ e.touchedAt j) :
    subtreeAt u (e.treeAt ⟨b, Nat.lt_succ_of_le hb⟩) =
      subtreeAt u (e.treeAt ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hb' : b < xs.length := Nat.lt_of_succ_le hb
      let jb : Fin xs.length := ⟨b, hb'⟩
      have hpres := (e.step_spec jb).1
      have hu_b : u ∈ elements (e.treeAt jb.castSucc) := (e.elements_treeAt jb.castSucc).symm ▸ hu
      have hstep := hpres.subtree_eq u hu_b (hnot jb (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self b))
      have hrec := ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hb')
        (fun j hj1 hj2 => hnot j hj1 (Nat.lt_succ_of_lt hj2))
      exact hstep.trans hrec

/-- Every `TouchedExecution` starting from an `Ordered` BST yields an arborally satisfied 2D point
set `executionPoints e` ([DemaineHarmonIaconoKanePatrascu2009]). -/
theorem arborallySatisfied_executionPoints {t : BinaryTree α} (ht : Ordered t) {xs : List α}
    (e : TouchedExecution t xs) :
    ArborallySatisfied (executionPoints e) := by
  have haux : ∀ p ∈ executionPoints e, ∀ q ∈ executionPoints e,
      p.1 ≠ q.1 → p.2 < q.2 → ∃ r ∈ executionPoints e, inBox p q r ∧ r ≠ p ∧ r ≠ q := by
    intro p hp q hq hxne htlt
    rcases p with ⟨x₁, t₁⟩; rcases q with ⟨x₂, t₂⟩
    dsimp only at hxne htlt
    have hx₁_touch : x₁ ∈ e.touchedAt t₁ := (mem_executionPoints e x₁ t₁).mp hp
    have hx₂_touch : x₂ ∈ e.touchedAt t₂ := (mem_executionPoints e x₂ t₂).mp hq
    have hx₁_t : x₁ ∈ elements t :=
      e.elements_treeAt t₁.castSucc ▸ (e.step_spec t₁).1.touched_subset hx₁_touch
    have hx₂_t : x₂ ∈ elements t :=
      e.elements_treeAt t₂.castSucc ▸ (e.step_spec t₂).1.touched_subset hx₂_touch
    set a := min x₁ x₂
    set b := max x₁ x₂
    let A : Finset α := (elements t).filter fun z => a ≤ z ∧ z ≤ b
    have hx₁_A : x₁ ∈ A := Finset.mem_filter.mpr ⟨hx₁_t, min_le_left _ _, le_max_left _ _⟩
    have hx₂_A : x₂ ∈ A := Finset.mem_filter.mpr ⟨hx₂_t, min_le_right _ _, le_max_right _ _⟩
    have hT1 : Ordered (e.treeAt t₁.succ) := e.ordered_treeAt ht t₁.succ
    have hA_sub : A ⊆ elements (e.treeAt t₁.succ) := by
      rw [e.elements_treeAt t₁.succ]
      exact Finset.filter_subset _ _
    have hA_conv : OrderConvex (elements (e.treeAt t₁.succ)) A := by
      intro u hu v hv y hy huy hyv
      rw [e.elements_treeAt t₁.succ] at hy
      obtain ⟨_, hau, _⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, _, hvb⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hy, hau.trans huy.le, hyv.le.trans hvb⟩
    obtain ⟨w, hwA, _, hw_anc⟩ :=
      topNode_eq_some_of_orderConvex hT1 hA_sub ⟨x₁, hx₁_A⟩ hA_conv
    obtain ⟨_, haw, hwb⟩ := Finset.mem_filter.mp hwA
    by_cases hwx : w = x₁
    · subst hwx
      by_cases hmid : ∃ j : Fin xs.length, t₁.val + 1 ≤ j.val ∧ j.val < t₂.val ∧
          w ∈ e.touchedAt j
      · obtain ⟨j, hj1, hj2, hwj⟩ := hmid
        refine ⟨(w, j), (mem_executionPoints e w j).mpr hwj,
          ⟨haw, hwb, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
        · simp only [min_eq_left htlt.le]; exact Fin.le_def.mpr (by omega)
        · simp only [max_eq_right htlt.le]; exact Fin.le_def.mpr (by omega)
        · have := congrArg (fun p : α × Fin xs.length => p.2.val) h; dsimp at this; omega
        · have := congrArg (fun p : α × Fin xs.length => p.2.val) h; dsimp at this; omega
      · push Not at hmid
        have hsub_eq := subtreeAt_treeAt_eq_of_not_touched e hx₁_t
          (Nat.succ_le_of_lt htlt) (Nat.le_of_lt t₂.isLt) hmid
        have hanc_t2 : Ancestor (e.treeAt t₂.castSucc) w x₂ := by
          have h1 : Ancestor (e.treeAt t₁.succ) w x₂ := hw_anc x₂ hx₂_A
          rw [Ancestor] at h1 ⊢
          exact hsub_eq.symm ▸ h1
        have hw_t2 : w ∈ e.touchedAt t₂ := (e.step_spec t₂).1.upper_before w x₂ hanc_t2 hx₂_touch
        refine ⟨(w, t₂), (mem_executionPoints e w t₂).mpr hw_t2,
          ⟨haw, hwb, ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
        · simp only [min_eq_left htlt.le]; exact htlt.le
        · simp only [max_eq_right htlt.le]; exact le_rfl
        · exact htlt.ne' (Prod.mk.inj h).2
        · exact hxne (Prod.mk.inj h).1
    · have hw_t1 : w ∈ e.touchedAt t₁ :=
        (e.step_spec t₁).1.upper_after w x₁ (hw_anc x₁ hx₁_A) hx₁_touch
      refine ⟨(w, t₁), (mem_executionPoints e w t₁).mpr hw_t1,
        ⟨haw, hwb, ?_, ?_⟩, fun h => hwx (Prod.mk.inj h).1, fun h => htlt.ne (Prod.mk.inj h).2⟩
      · simp only [min_eq_left htlt.le]; exact le_rfl
      · simp only [max_eq_right htlt.le]; exact htlt.le
  intro p hp q hq hxne htne
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact haux p hp q hq hxne hlt
  · obtain ⟨r, hr, hbox, hrq, hrp⟩ := haux q hq p hp hxne.symm hgt
    exact ⟨r, hr, (inBox_comm p q r).mpr hbox, hrp, hrq⟩

end ArboralSatisfaction

/-! ### Independent Unsatisfied Rectangles Lower Bound -/

section IndependentRectangles

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An axis-aligned rectangle spanned by a bottom point-corner `bot` and top point-corner `top`. -/
@[ext]
structure Rect (α β : Type*) where
  /-- Bottom point-corner `(x₁, t₁)`. -/
  bot : α × β
  /-- Top point-corner `(x₂, t₂)`. -/
  top : α × β
  deriving DecidableEq

/-- Left `x`-coordinate of `R`. -/
@[expose] def Rect.xLo (R : Rect α β) : α := min R.bot.1 R.top.1

/-- Right `x`-coordinate of `R`. -/
@[expose] def Rect.xHi (R : Rect α β) : α := max R.bot.1 R.top.1

/-- Bottom `t`-coordinate of `R`. -/
@[expose] def Rect.tLo (R : Rect α β) : β := R.bot.2

/-- Top `t`-coordinate of `R`. -/
@[expose] def Rect.tHi (R : Rect α β) : β := R.top.2

/-- Non-degeneracy of a rectangle (`bot.1 ≠ top.1` and `bot.2 < top.2`). -/
@[expose] def Rect.Valid (R : Rect α β) : Prop := R.bot.1 ≠ R.top.1 ∧ R.bot.2 < R.top.2

/-- Closed box membership in `R`. -/
@[expose] def Rect.Contains (R : Rect α β) (p : α × β) : Prop :=
  R.xLo ≤ p.1 ∧ p.1 ≤ R.xHi ∧ R.tLo ≤ p.2 ∧ p.2 ≤ R.tHi

/-- Strict open interior membership in `R`. -/
@[expose] def Rect.InInterior (R : Rect α β) (p : α × β) : Prop :=
  R.xLo < p.1 ∧ p.1 < R.xHi ∧ R.tLo < p.2 ∧ p.2 < R.tHi

/-- `R₁` has one of its four geometric corners strictly inside the open interior of `R₂`. -/
@[expose] def Rect.HasCornerInInterior (R₁ R₂ : Rect α β) : Prop :=
  R₂.InInterior (R₁.xLo, R₁.tLo) ∨ R₂.InInterior (R₁.xLo, R₁.tHi) ∨
    R₂.InInterior (R₁.xHi, R₁.tLo) ∨ R₂.InInterior (R₁.xHi, R₁.tHi)

/-- `R` is valid, has both point-corners in `X`, and contains no other point of `X`. -/
@[expose] def Rect.UnsatisfiedIn (R : Rect α β) (X : Finset (α × β)) : Prop :=
  R.Valid ∧ R.bot ∈ X ∧ R.top ∈ X ∧ ∀ u ∈ X, R.Contains u → u = R.bot ∨ u = R.top

/-- `I` is a finite set of **independent unsatisfied rectangles** over `X`
([DemaineHarmonIaconoKanePatrascu2009]): every `R ∈ I` is unsatisfied in `X`, and no two
distinct rectangles in `I` place a geometric corner of one in the strict interior of the other. -/
@[expose] def IndependentRects (X : Finset (α × β)) (I : Finset (Rect α β)) : Prop :=
  (∀ R ∈ I, R.UnsatisfiedIn X) ∧
    ∀ R₁ ∈ I, ∀ R₂ ∈ I, R₁ ≠ R₂ → ¬ R₁.HasCornerInInterior R₂

private theorem Rect.contains_bot {R : Rect α β} (h : R.Valid) : R.Contains R.bot :=
  ⟨min_le_left _ _, le_max_left _ _, le_rfl, h.2.le⟩

private theorem Rect.contains_top {R : Rect α β} (h : R.Valid) : R.Contains R.top :=
  ⟨min_le_right _ _, le_max_right _ _, h.2.le, le_rfl⟩

private theorem Rect.contains_iff_of_upRight {R : Rect α β} (hu : R.bot.1 < R.top.1) (p : α × β) :
    R.Contains p ↔ R.bot.1 ≤ p.1 ∧ p.1 ≤ R.top.1 ∧ R.bot.2 ≤ p.2 ∧ p.2 ≤ R.top.2 := by
  simp only [Rect.Contains, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi,
    min_eq_left hu.le, max_eq_right hu.le]

private theorem Rect.InInterior.contains {R : Rect α β} {p : α × β} (h : R.InInterior p) :
    R.Contains p :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

/-- An interior point of `R` shares no coordinate with a point-corner of `R`. -/
private theorem Rect.InInterior.ne_of_corner {R : Rect α β} {p c : α × β} (h : R.InInterior p)
    (hc : c = R.bot ∨ c = R.top) : p.1 ≠ c.1 ∧ p.2 ≠ c.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Rect.xLo, Rect.xHi] at h1 h2
  have hx : p.1 ≠ R.bot.1 ∧ p.1 ≠ R.top.1 := by
    rcases le_total R.bot.1 R.top.1 with h | h
    · exact ⟨((min_eq_left h).ge.trans_lt h1).ne', (h2.trans_le (max_eq_right h).le).ne⟩
    · exact ⟨(h2.trans_le (max_eq_left h).le).ne, ((min_eq_right h).ge.trans_lt h1).ne'⟩
  rcases hc with rfl | rfl
  exacts [⟨hx.1, h3.ne'⟩, ⟨hx.2, h4.ne⟩]

/-- The four geometric corners of `R₁` are the points `(p.1, q.2)` for point-corners `p, q`. -/
private theorem Rect.hasCornerInInterior_iff {R₁ R₂ : Rect α β} :
    R₁.HasCornerInInterior R₂ ↔ ∃ p q, (p = R₁.bot ∨ p = R₁.top) ∧ (q = R₁.bot ∨ q = R₁.top) ∧
      R₂.InInterior (p.1, q.2) := by
  simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi, or_and_right,
    exists_or, exists_and_left, exists_eq_left]
  rcases le_total R₁.bot.1 R₁.top.1 with h | h <;>
    simp only [h, min_eq_left, min_eq_right, max_eq_left, max_eq_right, or_assoc, or_comm,
      or_left_comm]

private theorem Rect.not_inInterior_of_unsat {R : Rect α β} {X : Finset (α × β)}
    (hunsat : R.UnsatisfiedIn X) {p : α × β} (hp : p ∈ X) : ¬ R.InInterior p := by
  intro hint
  rcases hunsat.2.2.2 p hp hint.contains with rfl | rfl
  · exact hint.2.2.1.ne rfl
  · exact hint.2.2.2.ne rfl

/-- Non-crossing bipartite graph bound: a bipartite edge set `G ⊆ A ×ˢ B` on linearly ordered
vertex sets with no crossing pair `e₁.1 < e₂.1 ∧ e₁.2 < e₂.2` has at most `A.card + B.card`
edges. -/
private theorem card_nonCrossing_le {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {A : Finset ι₁} {B : Finset ι₂} {G : Finset (ι₁ × ι₂)}
    (hsub : G ⊆ A ×ˢ B)
    (hnc : ∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2)) :
    G.card ≤ A.card + B.card := by
  classical
  have hgen : ∀ n : ℕ, ∀ {A : Finset ι₁} {B : Finset ι₂} {G : Finset (ι₁ × ι₂)},
      A.card + B.card = n → G ⊆ A ×ˢ B →
      (∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2)) → G.card ≤ A.card + B.card := by
    intro n
    induction n with
    | zero =>
      intro A B G hsum hsub _
      have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
      have hG : G = ∅ := Finset.subset_empty.mp (by simpa [hA] using hsub)
      simp [hG]
    | succ n ih =>
      intro A B G hsum hsub hnc
      by_cases hGne : G.Nonempty
      · have hA_img : (G.image Prod.fst).Nonempty := hGne.image _
        let a₀ := (G.image Prod.fst).min' hA_img
        have ha₀_img : a₀ ∈ G.image Prod.fst := Finset.min'_mem _ hA_img
        let Ga := G.filter fun e => e.1 = a₀
        have hGa_ne : Ga.Nonempty := by
          obtain ⟨e, heG, hea⟩ := Finset.mem_image.mp ha₀_img
          exact ⟨e, Finset.mem_filter.mpr ⟨heG, hea⟩⟩
        let b₀ := (Ga.image Prod.snd).max' (hGa_ne.image _)
        have hb₀_img : b₀ ∈ Ga.image Prod.snd := Finset.max'_mem _ (hGa_ne.image _)
        have he₀G : (a₀, b₀) ∈ G := by
          obtain ⟨e, heGa, heb⟩ := Finset.mem_image.mp hb₀_img
          obtain ⟨heG, hea⟩ := Finset.mem_filter.mp heGa
          rcases e with ⟨a, b⟩; dsimp at hea heb; subst hea; subst heb; exact heG
        have ha₀A : a₀ ∈ A := (Finset.mem_product.mp (hsub he₀G)).1
        have hb₀B : b₀ ∈ B := (Finset.mem_product.mp (hsub he₀G)).2
        by_cases huniq : ∀ e ∈ Ga, e = (a₀, b₀)
        · let G' := G.erase (a₀, b₀)
          have hsub' : G' ⊆ (A.erase a₀) ×ˢ B := by
            intro e he
            obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
            obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
            refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, he1⟩, he2⟩
            intro hea
            exact hne (huniq e (Finset.mem_filter.mpr ⟨heG, hea⟩))
          have hsum' : (A.erase a₀).card + B.card = n := by
            rw [Finset.card_erase_of_mem ha₀A]
            have : 1 ≤ A.card := Finset.card_pos.mpr ⟨a₀, ha₀A⟩
            omega
          have hih := ih hsum' hsub' fun e₁ he₁ e₂ he₂ =>
            hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
          have hcard : G.card = G'.card + 1 := (Finset.card_erase_add_one he₀G).symm
          omega
        · push Not at huniq
          obtain ⟨e₁, he₁Ga, he₁_ne⟩ := huniq
          obtain ⟨he₁G, he₁a⟩ := Finset.mem_filter.mp he₁Ga
          have hb₁_lt : e₁.2 < b₀ := by
            have hle : e₁.2 ≤ b₀ :=
              Finset.le_max' (Ga.image Prod.snd) e₁.2 (Finset.mem_image.mpr ⟨e₁, he₁Ga, rfl⟩)
            refine lt_of_le_of_ne hle fun hbe => he₁_ne (Prod.ext he₁a hbe)
          let G' := G.erase (a₀, b₀)
          have hsub' : G' ⊆ A ×ˢ (B.erase b₀) := by
            intro e he
            obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
            obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
            refine Finset.mem_product.mpr ⟨he1, Finset.mem_erase.mpr ⟨?_, he2⟩⟩
            intro heb
            have ha_le : a₀ ≤ e.1 :=
              Finset.min'_le (G.image Prod.fst) e.1 (Finset.mem_image.mpr ⟨e, heG, rfl⟩)
            have ha_lt : a₀ < e.1 :=
              lt_of_le_of_ne ha_le fun hea => hne (Prod.ext hea.symm heb)
            exact hnc e₁ he₁G e heG ⟨he₁a.symm ▸ ha_lt, heb ▸ hb₁_lt⟩
          have hsum' : A.card + (B.erase b₀).card = n := by
            rw [Finset.card_erase_of_mem hb₀B]
            have : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, hb₀B⟩
            omega
          have hih := ih hsum' hsub' fun e₁ he₁ e₂ he₂ =>
            hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
          have hcard : G.card = G'.card + 1 := (Finset.card_erase_add_one he₀G).symm
          omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hGne]; simp
  exact hgen (A.card + B.card) rfl hsub hnc

/-- Two-interval overlap bound on a linear order. -/
private theorem card_add_card_le_union_add_one {ι : Type*} [LinearOrder ι]
    {A B : Finset ι} (hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    A.card + B.card ≤ (A ∪ B).card + 1 := by
  classical
  have hinter : (A ∩ B).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    exact le_antisymm (hle x hxA y hyB) (hle y hyA x hxB)
  have h := Finset.card_union_add_card_inter A B
  omega

/-- Three-interval overlap bound: if `A ≤ B ≤ C` elementwise inside `U`, then
`A.card + B.card + C.card ≤ U.card + 2`. -/
private theorem card_three_ordered_subsets_le {ι : Type*} [LinearOrder ι]
    {U A B C : Finset ι} (hAU : A ⊆ U) (hBU : B ⊆ U) (hCU : C ⊆ U)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) (hBC : ∀ b ∈ B, ∀ c ∈ C, b ≤ c)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, a ≤ c) :
    A.card + B.card + C.card ≤ U.card + 2 := by
  classical
  have h1 := card_add_card_le_union_add_one hAB
  have hAB_C : ∀ w ∈ A ∪ B, ∀ c ∈ C, w ≤ c := fun w hw c hc =>
    (Finset.mem_union.mp hw).elim (fun h => hAC w h c hc) (fun h => hBC w h c hc)
  have h2 := card_add_card_le_union_add_one hAB_C
  have hsub : (A ∪ B) ∪ C ⊆ U := Finset.union_subset (Finset.union_subset hAU hBU) hCU
  have hcard : ((A ∪ B) ∪ C).card ≤ U.card := Finset.card_le_card hsub
  omega

/-- Horizontal reflection `x ↦ OrderDual.toDual x` on 2D points. -/
private def flipXPt (p : α × β) : αᵒᵈ × β := (OrderDual.toDual p.1, p.2)

/-- Horizontal reflection on rectangles, exchanging up-left and up-right orientations. -/
private def flipXRect (R : Rect α β) : Rect αᵒᵈ β := ⟨flipXPt R.bot, flipXPt R.top⟩

omit [LinearOrder α] [LinearOrder β] in
private theorem flipXPt_inj : Function.Injective (flipXPt (α := α) (β := β)) := fun _ _ h =>
  Prod.ext (OrderDual.toDual.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

omit [LinearOrder α] [LinearOrder β] in
private theorem flipXRect_inj : Function.Injective (flipXRect (α := α) (β := β)) := fun _ _ h =>
  Rect.ext (flipXPt_inj (congrArg Rect.bot h)) (flipXPt_inj (congrArg Rect.top h))

omit [LinearOrder β] in
private theorem flipXRect_xLo (R : Rect α β) :
    (flipXRect R).xLo = OrderDual.toDual R.xHi := rfl

omit [LinearOrder β] in
private theorem flipXRect_xHi (R : Rect α β) :
    (flipXRect R).xHi = OrderDual.toDual R.xLo := rfl

private theorem flipXRect_contains (R : Rect α β) (p : α × β) :
    (flipXRect R).Contains (flipXPt p) ↔ R.Contains p := by
  simp only [Rect.Contains, flipXRect, flipXPt, Rect.tLo, Rect.tHi, Rect.xLo, Rect.xHi]
  change OrderDual.toDual (max R.bot.1 R.top.1) ≤ OrderDual.toDual p.1 ∧
      OrderDual.toDual p.1 ≤ OrderDual.toDual (min R.bot.1 R.top.1) ∧ _ ↔ _
  simp only [OrderDual.toDual_le_toDual]
  tauto

private theorem flipXRect_inInterior (R : Rect α β) (p : α × β) :
    (flipXRect R).InInterior (flipXPt p) ↔ R.InInterior p := by
  simp only [Rect.InInterior, flipXRect, flipXPt, Rect.tLo, Rect.tHi, Rect.xLo, Rect.xHi]
  change OrderDual.toDual (max R.bot.1 R.top.1) < OrderDual.toDual p.1 ∧
      OrderDual.toDual p.1 < OrderDual.toDual (min R.bot.1 R.top.1) ∧ _ ↔ _
  simp only [OrderDual.toDual_lt_toDual]
  tauto

private theorem flipXRect_hasCornerInInterior (R₁ R₂ : Rect α β) :
    (flipXRect R₁).HasCornerInInterior (flipXRect R₂) ↔ R₁.HasCornerInInterior R₂ := by
  simp only [Rect.HasCornerInInterior, flipXRect, Rect.tLo, Rect.tHi]
  change (flipXRect R₂).InInterior (flipXPt (R₁.xHi, R₁.tLo)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xHi, R₁.tHi)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xLo, R₁.tLo)) ∨
      (flipXRect R₂).InInterior (flipXPt (R₁.xLo, R₁.tHi)) ↔ _
  simp only [flipXRect_inInterior]
  tauto

private theorem independentRects_flipX {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) :
    IndependentRects (X.image flipXPt) (I.image flipXRect) := by
  refine ⟨fun R' hR' => ?_, fun R₁' hR₁' R₂' hR₂' hne => ?_⟩
  · obtain ⟨R, hRI, rfl⟩ := Finset.mem_image.mp hR'
    obtain ⟨⟨hx, ht⟩, hbot, htop, hunsat⟩ := hI.1 R hRI
    refine ⟨⟨fun h => hx (OrderDual.toDual.injective h), ht⟩,
      Finset.mem_image_of_mem _ hbot, Finset.mem_image_of_mem _ htop, fun u' hu' hcont => ?_⟩
    obtain ⟨u, huX, rfl⟩ := Finset.mem_image.mp hu'
    rcases hunsat u huX ((flipXRect_contains R u).mp hcont) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp hR₁'
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hR₂'
    have hne' : R₁ ≠ R₂ := fun h => hne (h ▸ rfl)
    rw [flipXRect_hasCornerInInterior]
    exact hI.2 R₁ hR₁ R₂ hR₂ hne'

/-- Points `c i` (`i ∈ S`) that are coordinatewise comparable only when equal (an antichain) are
determined by either coordinate and strictly anti-ordered. -/
private theorem antichain_facts {ι : Type*} {S : Finset ι} {c : ι → α × β}
    (h : ∀ i ∈ S, ∀ j ∈ S, (c i).1 ≤ (c j).1 → (c i).2 ≤ (c j).2 → c i = c j)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ((c i).1 = (c j).1 → c i = c j) ∧ ((c i).2 = (c j).2 → c i = c j) ∧
      ((c i).1 < (c j).1 → (c j).2 < (c i).2) := by
  refine ⟨fun e => ?_, fun e => ?_, fun hl => lt_of_not_ge fun h' =>
    hl.ne (congrArg Prod.fst (h i hi j hj hl.le h'))⟩
  · rcases le_total (c i).2 (c j).2 with h' | h'
    exacts [h i hi j hj e.le h', (h j hj i hi e.ge h').symm]
  · rcases le_total (c i).1 (c j).1 with h' | h'
    exacts [h i hi j hj h' e.le, (h j hj i hi h' e.ge).symm]

/-- Any corner `p ∈ X` lying inside an up-right rectangle `R ∈ I` containing `r ∉ X` must be
`R.bot` if `p ≤ r` coordinatewise and `R.top` if `r ≤ p` coordinatewise. -/
private theorem upRight_eq_of_contains {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R : Rect α β} (hRI : R ∈ I) (hcR : R.Contains r) (huR : R.bot.1 < R.top.1)
    {p : α × β} (hpX : p ∈ X) (hcp : R.Contains p) :
    (p.1 ≤ r.1 → p.2 ≤ r.2 → p = R.bot) ∧ (r.1 ≤ p.1 → r.2 ≤ p.2 → p = R.top) := by
  have hR := (Rect.contains_iff_of_upRight huR r).mp hcR
  rcases (hI.1 R hRI).2.2.2 p hpX hcp with rfl | rfl
  · refine ⟨fun _ _ => rfl, fun hx ht => ?_⟩
    have hpr : R.bot = r := Prod.ext (le_antisymm hR.1 hx) (le_antisymm hR.2.2.1 ht)
    exact (hr (hpr ▸ hpX)).elim
  · refine ⟨fun hx ht => ?_, fun _ _ => rfl⟩
    have hpr : R.top = r := Prod.ext (le_antisymm hx hR.2.1) (le_antisymm ht hR.2.2.2)
    exact (hr (hpr ▸ hpX)).elim

open scoped Classical in
/-- Bound on the number of up-right (`bot.1 < top.1`) rectangles in `I` containing `r ∉ X`:
splitting them at `r` retains all but at most `6` rectangles. -/
private theorem card_upRight_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    let S := I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1
    let PL := (S.image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2
    let PR := (S.image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2
    S.card ≤ PL.card + PR.card + 6 := by
  intro S PL PR
  have hS : ∀ R ∈ S, R ∈ I ∧ R.Contains r ∧ R.bot.1 < R.top.1 ∧
      (R.bot.1 ≤ r.1 ∧ r.1 ≤ R.top.1 ∧ R.bot.2 ≤ r.2 ∧ r.2 ≤ R.top.2) := fun R hR => by
    obtain ⟨hRI, hc, hu⟩ := Finset.mem_filter.mp hR
    exact ⟨hRI, hc, hu, (Rect.contains_iff_of_upRight hu r).mp hc⟩
  have hPL : ∀ {p}, p ∈ PL → p.1 < r.1 ∧ p.2 < r.2 := fun h => (Finset.mem_filter.mp h).2
  have hPR : ∀ {q}, q ∈ PR → r.1 < q.1 ∧ r.2 < q.2 := fun h => (Finset.mem_filter.mp h).2
  -- The bottom (top) point-corners of `S` form antichains.
  have hB : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.bot.1 ≤ R₂.bot.1 → R₁.bot.2 ≤ R₂.bot.2 → R₁.bot = R₂.bot := by
    intro A hA B hB' hx ht
    obtain ⟨hAI, hAr, hAu, hA⟩ := hS A hA
    obtain ⟨hBI, -, -, hB⟩ := hS B hB'
    exact ((upRight_eq_of_contains hI hr hAI hAr hAu (hI.1 B hBI).2.1
      ((Rect.contains_iff_of_upRight hAu _).mpr ⟨hx, hB.1.trans hA.2.1, ht,
        hB.2.2.1.trans hA.2.2.2⟩)).1 hB.1 hB.2.2.1).symm
  have hT : ∀ R₁ ∈ S, ∀ R₂ ∈ S, R₁.top.1 ≤ R₂.top.1 → R₁.top.2 ≤ R₂.top.2 → R₁.top = R₂.top := by
    intro A hA B hB' hx ht
    obtain ⟨hAI, -, -, hA⟩ := hS A hA
    obtain ⟨hBI, hBr, hBu, hB⟩ := hS B hB'
    exact (upRight_eq_of_contains hI hr hBI hBr hBu (hI.1 A hAI).2.2.1
      ((Rect.contains_iff_of_upRight hBu _).mpr ⟨hB.1.trans hA.2.1, hx,
        hB.2.2.1.trans hA.2.2.2, ht⟩)).2 hA.2.1 hA.2.2.2
  have hBf := fun {R₁ R₂} (h1 : R₁ ∈ S) (h2 : R₂ ∈ S) => antichain_facts (c := Rect.bot) hB h1 h2
  have hTf := fun {R₁ R₂} (h1 : R₁ ∈ S) (h2 : R₂ ∈ S) => antichain_facts (c := Rect.top) hT h1 h2
  -- Independence: no point `(p.1, q.2)` for point-corners `p, q` of `R₂ ∈ S` lies inside `R₁ ∈ S`.
  have hcorner : ∀ R₁ ∈ S, ∀ R₂ ∈ S, ∀ p q : α × β, (p = R₂.bot ∨ p = R₂.top) →
      (q = R₂.bot ∨ q = R₂.top) → R₁.bot.1 < p.1 → p.1 < R₁.top.1 → R₁.bot.2 < q.2 →
      q.2 < R₁.top.2 → False := by
    intro R₁ h1 R₂ h2 p q hp hq hx1 hx2 ht1 ht2
    obtain ⟨h1I, -, h1u, -⟩ := hS R₁ h1
    by_cases he : R₂ = R₁
    · subst he
      rcases hp with rfl | rfl
      exacts [lt_irrefl _ hx1, lt_irrefl _ hx2]
    refine hI.2 R₂ (hS R₂ h2).1 R₁ h1I he (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, ?_⟩)
    simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi, min_eq_left h1u.le,
      max_eq_right h1u.le]
    exact ⟨hx1, hx2, ht1, ht2⟩
  -- Split `S` by whether each point-corner is strictly off the axes through `r`.
  let H₀ := S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR
  let HL := S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1
  let HB := S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2
  let HR := S.filter fun R => R.bot.1 = r.1 ∧ R.top ∈ PR
  let HT := S.filter fun R => R.bot.2 = r.2 ∧ R.top ∈ PR
  let Hbb := S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR
  have hoff : ∀ R ∈ S, (R.bot ∈ PL ∨ R.bot.1 = r.1 ∨ R.bot.2 = r.2) ∧
      (R.top ∈ PR ∨ R.top.1 = r.1 ∨ R.top.2 = r.2) := by
    intro R hR
    obtain ⟨-, -, -, hb1, ht1, hb2, ht2⟩ := hS R hR
    simp only [PL, PR, Finset.mem_filter, Finset.mem_image_of_mem _ hR, true_and]
    constructor
    · rcases hb1.lt_or_eq with h1 | h1 <;> rcases hb2.lt_or_eq with h2 | h2 <;> simp [h1, h2]
    · rcases ht1.lt_or_eq with h1 | h1 <;> rcases ht2.lt_or_eq with h2 | h2 <;> simp [h1, h2]
  have hcover : S ⊆ H₀ ∪ HL ∪ HB ∪ HR ∪ HT ∪ Hbb := by
    intro R hR
    obtain ⟨hL, hR'⟩ := hoff R hR
    by_cases h1 : R.bot ∈ PL <;> by_cases h2 : R.top ∈ PR
    · simp [H₀, hR, h1, h2]
    · rcases hR'.resolve_left h2 with h | h <;> simp [HL, HB, hR, h1, h]
    · rcases hL.resolve_left h1 with h | h <;> simp [HR, HT, hR, h2, h]
    · simp [Hbb, hR, h1, h2]
  have hScard : S.card ≤ H₀.card + HL.card + HB.card + HR.card + HT.card + Hbb.card :=
    (Finset.card_le_card hcover).trans (by
      grw [Finset.card_union_le, Finset.card_union_le, Finset.card_union_le,
        Finset.card_union_le, Finset.card_union_le])
  -- `H₀` is a non-crossing bipartite graph between bottom and top `x`-coordinates.
  let A₀ := H₀.image fun R => R.bot.1
  let B₀ := H₀.image fun R => R.top.1
  have hH₀ : H₀.card ≤ A₀.card + B₀.card := by
    have hinj : Set.InjOn (fun R : Rect α β => (R.bot.1, R.top.1)) H₀ := fun R₁ h1 R₂ h2 e => by
      have h1S := (Finset.mem_filter.mp h1).1
      have h2S := (Finset.mem_filter.mp h2).1
      exact Rect.ext ((hBf h1S h2S).1 (Prod.mk.inj e).1) ((hTf h1S h2S).1 (Prod.mk.inj e).2)
    rw [← Finset.card_image_of_injOn hinj]
    refine card_nonCrossing_le (fun e he => ?_) fun e₁ he₁ e₂ he₂ ⟨hx1, hx2⟩ => ?_
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hR, Finset.mem_image_of_mem _ hR⟩
    obtain ⟨R₁, h1, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨R₂, h2, rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨h1S, -, h1R⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2L, -⟩ := Finset.mem_filter.mp h2
    exact hcorner R₁ h1S R₂ h2S R₂.bot R₂.top (.inl rfl) (.inr rfl) hx1
      ((hPL h2L).1.trans (hPR h1R).1) ((hS R₁ h1S).2.2.2.2.2.1.trans_lt (hPR (Finset.mem_filter.mp
        h2).2.2).2) ((hTf h1S h2S).2.2 hx2)
  -- The other parts inject into the `x`-coordinates of their point-corners off the axes.
  let AL := HL.image fun R => R.bot.1
  let AB := HB.image fun R => R.bot.1
  let BR := HR.image fun R => R.top.1
  let BT := HT.image fun R => R.top.1
  have hHL : HL.card ≤ AL.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, -, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, -, e2⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((hBf h1S h2S).1 e) ((hTf h1S h2S).1 (e1.trans e2.symm))).ge
  have hHB : HB.card ≤ AB.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, -, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, -, e2⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((hBf h1S h2S).1 e) ((hTf h1S h2S).2.1 (e1.trans e2.symm))).ge
  have hHR : HR.card ≤ BR.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, e1, -⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, e2, -⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((hBf h1S h2S).1 (e1.trans e2.symm)) ((hTf h1S h2S).1 e)).ge
  have hHT : HT.card ≤ BT.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, e1, -⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, e2, -⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((hBf h1S h2S).2.1 (e1.trans e2.symm)) ((hTf h1S h2S).1 e)).ge
  -- Three ordered families of `x`-coordinates inside `PL` (resp. `PR`) overlap in at most one
  -- point pairwise.
  have hthree : ∀ {A B C : Finset (Rect α β)} {g : Rect α β → α × β} {P : Finset (α × β)},
      (∀ R ∈ A, g R ∈ P) → (∀ R ∈ B, g R ∈ P) → (∀ R ∈ C, g R ∈ P) →
      (∀ R₁ ∈ A, ∀ R₂ ∈ B, (g R₂).1 < (g R₁).1 → False) →
      (∀ R₁ ∈ B, ∀ R₂ ∈ C, (g R₂).1 < (g R₁).1 → False) →
      (∀ R₁ ∈ A, ∀ R₂ ∈ C, (g R₂).1 < (g R₁).1 → False) →
      (A.image fun R => (g R).1).card + (B.image fun R => (g R).1).card +
        (C.image fun R => (g R).1).card ≤ P.card + 2 := by
    intro A B C g P hA hB hC hAB hBC hAC
    have hsub : ∀ {H : Finset (Rect α β)}, (∀ R ∈ H, g R ∈ P) →
        (H.image fun R => (g R).1) ⊆ P.image Prod.fst :=
      fun hH => Finset.image_subset_iff.mpr fun R hR => Finset.mem_image_of_mem Prod.fst (hH R hR)
    have hle : ∀ {H₁ H₂ : Finset (Rect α β)},
        (∀ R₁ ∈ H₁, ∀ R₂ ∈ H₂, (g R₂).1 < (g R₁).1 → False) →
        ∀ a ∈ H₁.image fun R => (g R).1, ∀ b ∈ H₂.image fun R => (g R).1, a ≤ b := by
      intro H₁ H₂ h a ha b hb
      obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hb
      exact not_lt.mp (h R₁ hR₁ R₂ hR₂)
    have h := card_three_ordered_subsets_le (hsub hA) (hsub hB) (hsub hC) (hle hAB) (hle hBC)
      (hle hAC)
    have : (P.image Prod.fst).card ≤ P.card := Finset.card_image_le
    omega
  -- `AB ≤ A₀ ≤ AL` inside `PL`.
  have hPL_bound : AB.card + A₀.card + AL.card ≤ PL.card + 2 := by
    refine hthree (g := Rect.bot) (fun R hR => (Finset.mem_filter.mp hR).2.1)
      (fun R hR => (Finset.mem_filter.mp hR).2.1) (fun R hR => (Finset.mem_filter.mp hR).2.1)
      (fun R₁ h1 R₂ h2 hlt => ?_) (fun R₁ h1 R₂ h2 hlt => ?_) (fun R₁ h1 R₂ h2 hlt => ?_)
    · obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
      exact hcorner R₂ h2S R₁ h1S R₁.bot R₁.top (.inl rfl) (.inr rfl) hlt
        ((hPL h1L).1.trans (hPR h2R).1) (e1 ▸ (hPL h2L).2) (e1 ▸ (hPR h2R).2)
    · obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
      exact hcorner R₂ h2S R₁ h1S R₁.bot R₁.top (.inl rfl) (.inr rfl) hlt (e2 ▸ (hPL h1L).1)
        ((hPL h2L).2.trans (hPR h1R).2) ((hTf h2S h1S).2.2 (e2 ▸ (hPR h1R).1))
    · obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
      have ht2 : r.2 < R₂.top.2 := (hS R₂ h2S).2.2.2.2.2.2.lt_of_ne fun h =>
        hr (Prod.ext e2.symm h ▸ (hI.1 R₂ (hS R₂ h2S).1).2.2.1)
      exact hcorner R₂ h2S R₁ h1S R₁.bot R₁.top (.inl rfl) (.inr rfl) hlt (e2 ▸ (hPL h1L).1)
        (e1 ▸ (hPL h2L).2) (e1 ▸ ht2)
  -- `BR ≤ B₀ ≤ BT` inside `PR`.
  have hPR_bound : BR.card + B₀.card + BT.card ≤ PR.card + 2 := by
    refine hthree (g := Rect.top) (fun R hR => (Finset.mem_filter.mp hR).2.2)
      (fun R hR => (Finset.mem_filter.mp hR).2.2) (fun R hR => (Finset.mem_filter.mp hR).2.2)
      (fun R₁ h1 R₂ h2 hlt => ?_) (fun R₁ h1 R₂ h2 hlt => ?_) (fun R₁ h1 R₂ h2 hlt => ?_)
    · obtain ⟨h1S, e1, h1R⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
      exact hcorner R₂ h2S R₁ h1S R₁.bot R₁.top (.inl rfl) (.inr rfl) (e1 ▸ (hPL h2L).1)
        (e1 ▸ (hPR h2R).1) ((hPL h2L).2.trans (hPR h1R).2) ((hTf h2S h1S).2.2 hlt)
    · obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, e2, h2R⟩ := Finset.mem_filter.mp h2
      exact hcorner R₁ h1S R₂ h2S R₂.top R₂.bot (.inr rfl) (.inl rfl)
        ((hPL h1L).1.trans (hPR h2R).1) hlt (e2 ▸ (hPL h1L).2) (e2 ▸ (hPR h1R).2)
    · obtain ⟨h1S, e1, h1R⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, e2, h2R⟩ := Finset.mem_filter.mp h2
      have hb2 : R₁.bot.2 < r.2 := (hS R₁ h1S).2.2.2.2.2.1.lt_of_ne fun h =>
        hr (Prod.ext e1 h ▸ (hI.1 R₁ (hS R₁ h1S).1).2.1)
      exact hcorner R₁ h1S R₂ h2S R₂.top R₂.bot (.inr rfl) (.inl rfl)
        (e1 ▸ (hPR h2R).1) hlt (e2 ▸ hb2) (e2 ▸ (hPR h1R).2)
  -- At most two rectangles have both point-corners on the axes through `r`: one with
  -- `bot.1 = r.1, top.2 = r.2` and one with `bot.2 = r.2, top.1 = r.1`.
  have hHbb : Hbb.card ≤ 2 := by
    have hspec : ∀ R ∈ Hbb, R ∈ S ∧ ((R.bot.1 = r.1 ∧ R.top.2 = r.2) ∨
        (R.bot.1 ≠ r.1 ∧ R.bot.2 = r.2 ∧ R.top.1 = r.1)) := by
      intro R hR
      obtain ⟨hRS, hL, hR'⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRI, -, hu, -⟩ := hS R hRS
      obtain ⟨⟨-, hv⟩, hbX, -⟩ := hI.1 R hRI
      have hbr : R.bot ≠ r := fun h => hr (h ▸ hbX)
      obtain ⟨hL | hL | hL, hR'' | hR'' | hR''⟩ := hoff R hRS <;>
        first
        | exact absurd hL ‹_›
        | exact absurd hR'' ‹_›
        | exact absurd hu (by rw [hL, hR'']; exact lt_irrefl _)
        | exact absurd hv (by rw [hL, hR'']; exact lt_irrefl _)
        | exact ⟨hRS, .inl ⟨hL, hR''⟩⟩
        | exact ⟨hRS, .inr ⟨fun h => hbr (Prod.ext h hL), hL, hR''⟩⟩
    calc Hbb.card ≤ (Finset.univ : Finset Bool).card :=
          Finset.card_le_card_of_injOn (fun R => decide (R.bot.1 = r.1))
            (fun _ _ => Finset.mem_univ _) fun R₁ h1 R₂ h2 e => by
            obtain ⟨h1S, s1⟩ := hspec R₁ h1
            obtain ⟨h2S, s2⟩ := hspec R₂ h2
            rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
            · exact Rect.ext ((hBf h1S h2S).1 (s1.1.trans s2.1.symm))
                ((hTf h1S h2S).2.1 (s1.2.trans s2.2.symm))
            · simp [s1.1, s2.1] at e
            · simp [s1.1, s2.1] at e
            · exact Rect.ext ((hBf h1S h2S).2.1 (s1.2.1.trans s2.2.1.symm))
                ((hTf h1S h2S).1 (s1.2.2.trans s2.2.2.symm))
      _ = 2 := rfl
  omega

open scoped Classical in
/-- Mirror bound on up-left (`top.1 < bot.1`) rectangles containing `r ∉ X`, deduced by
horizontal reflection `flipXRect` from `card_upRight_hit_le`. -/
private theorem card_upLeft_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    let S := I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1
    let QR := (S.image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2
    let QL := (S.image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2
    S.card ≤ QR.card + QL.card + 6 := by
  intro S QR QL
  have hr' : flipXPt r ∉ X.image flipXPt := fun h => by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
    exact hr (flipXPt_inj heq ▸ hu)
  have hdual := card_upRight_hit_le (independentRects_flipX hI) hr'
  dsimp only at hdual
  let S' := (I.image flipXRect).filter fun R => R.Contains (flipXPt r) ∧ R.bot.1 < R.top.1
  let PL' := (S'.image Rect.bot).filter fun p => p.1 < (flipXPt r).1 ∧ p.2 < (flipXPt r).2
  let PR' := (S'.image Rect.top).filter fun q => (flipXPt r).1 < q.1 ∧ (flipXPt r).2 < q.2
  have hS_eq : S' = S.image flipXRect := by
    ext R'
    simp only [S', S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨R, hRI, rfl⟩, hcont, hlt⟩
      refine ⟨R, ⟨hRI, (flipXRect_contains R r).mp hcont, ?_⟩, rfl⟩
      exact OrderDual.toDual_lt_toDual.mp hlt
    · rintro ⟨R, ⟨hRI, hcont, hlt⟩, rfl⟩
      refine ⟨⟨R, hRI, rfl⟩, (flipXRect_contains R r).mpr hcont, ?_⟩
      exact OrderDual.toDual_lt_toDual.mpr hlt
  have hproj_eq : ∀ (proj : Rect α β → α × β) (proj' : Rect αᵒᵈ β → αᵒᵈ × β)
      (_hproj : ∀ R, proj' (flipXRect R) = flipXPt (proj R))
      (cond : α × β → Prop) (cond' : αᵒᵈ × β → Prop)
      [DecidablePred cond] [DecidablePred cond']
      (_hcond : ∀ p, cond' (flipXPt p) ↔ cond p),
      (S'.image proj').filter cond' = ((S.image proj).filter cond).image flipXPt := by
    intro proj proj' hproj cond cond' _ _ hcond
    ext p'
    simp only [hS_eq, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, ⟨R, hRS, rfl⟩, rfl⟩, hc'⟩
      rw [hproj R] at hc'
      exact ⟨proj R, ⟨⟨R, hRS, rfl⟩, (hcond _).mp hc'⟩, (hproj R).symm⟩
    · rintro ⟨p, ⟨⟨R, hRS, rfl⟩, hc⟩, rfl⟩
      exact ⟨⟨flipXRect R, ⟨R, hRS, rfl⟩, hproj R⟩, (hcond _).mpr hc⟩
  have hPL_eq : PL' = QR.image flipXPt :=
    hproj_eq Rect.bot Rect.bot (fun _ => rfl)
      (fun p => r.1 < p.1 ∧ p.2 < r.2)
      (fun p => p.1 < (flipXPt r).1 ∧ p.2 < (flipXPt r).2)
      fun p => by simp only [flipXPt, OrderDual.toDual_lt_toDual]
  have hPR_eq : PR' = QL.image flipXPt :=
    hproj_eq Rect.top Rect.top (fun _ => rfl)
      (fun q => q.1 < r.1 ∧ r.2 < q.2)
      (fun q => (flipXPt r).1 < q.1 ∧ (flipXPt r).2 < q.2)
      fun q => by simp only [flipXPt, OrderDual.toDual_lt_toDual]
  rw [show S.card = S'.card from (hS_eq ▸ Finset.card_image_of_injective S flipXRect_inj).symm,
    show QR.card = PL'.card from (hPL_eq ▸ Finset.card_image_of_injective QR flipXPt_inj).symm,
    show QL.card = PR'.card from (hPR_eq ▸ Finset.card_image_of_injective QL flipXPt_inj).symm]
  exact hdual

private theorem not_xLo_split_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {R₀ R₁ : Rect α β} (h0 : R₀ ∈ I) (h1 : R₁ ∈ I)
    {r : α × β} (hr0 : R₀.Contains r) (hr1 : ¬ R₁.Contains r) :
    ¬ R₁.InInterior (R₀.xLo, r.2) := by
  have hne : R₀ ≠ R₁ := fun h => hr1 (h ▸ hr0)
  have h01 := hI.2 R₀ h0 R₁ h1 hne
  have h10 := hI.2 R₁ h1 R₀ h0 hne.symm
  have h0_unsat := hI.1 R₀ h0
  have h1_unsat := hI.1 R₁ h1
  intro ⟨hx1, hx2, ht1, ht2⟩
  have hxhi : R₁.xHi < r.1 := by
    by_contra hle; push Not at hle
    exact hr1 ⟨hx1.le.trans hr0.1, hle, ht1.le, ht2.le⟩
  have hxhi_lt : R₁.xHi < R₀.xHi := lt_of_lt_of_le hxhi hr0.2.1
  have hxhi_gt : R₀.xLo < R₁.xHi := hx2
  by_cases htl1 : R₁.tLo < R₀.tLo
  · exact h01 (.inl ⟨hx1, hx2, htl1, lt_of_le_of_lt hr0.2.2.1 ht2⟩)
  by_cases hth1 : R₀.tHi < R₁.tHi
  · exact h01 (.inr (.inl ⟨hx1, hx2, lt_of_lt_of_le ht1 hr0.2.2.2, hth1⟩))
  by_cases htl0 : R₀.tLo < R₁.tLo
  · exact h10 (.inr (.inr (.inl ⟨hxhi_gt, hxhi_lt, htl0, lt_of_lt_of_le ht1 hr0.2.2.2⟩)))
  by_cases hth0 : R₁.tHi < R₀.tHi
  · exact h10 (.inr (.inr (.inr ⟨hxhi_gt, hxhi_lt, lt_of_le_of_lt hr0.2.2.1 ht2, hth0⟩)))
  have htl_eq : R₀.tLo = R₁.tLo := le_antisymm (le_of_not_gt htl1) (le_of_not_gt htl0)
  have hth_eq : R₀.tHi = R₁.tHi := le_antisymm (le_of_not_gt hth0) (le_of_not_gt hth1)
  have hnot_xmid : ∀ p : α × β, p = R₀.bot ∨ p = R₀.top → ¬ (R₀.xLo < p.1 ∧ p.1 < R₀.xHi) := by
    rintro p (rfl | rfl) ⟨h1, h2⟩
    · rcases le_total R₀.bot.1 R₀.top.1 with h | h
      · exact h1.ne (min_eq_left h)
      · exact h2.ne' (max_eq_left h)
    · rcases le_total R₀.bot.1 R₀.top.1 with h | h
      · exact h2.ne' (max_eq_right h)
      · exact h1.ne (min_eq_right h)
  rcases lt_or_gt_of_ne h1_unsat.1.1 with hlt1 | hgt1
  · have htop1_x : R₁.top.1 = R₁.xHi := (max_eq_right hlt1.le).symm
    have hcont0 : R₀.Contains R₁.top :=
      ⟨htop1_x ▸ hxhi_gt.le, htop1_x ▸ hxhi_lt.le, htl_eq ▸ h1_unsat.1.2.le, hth_eq ▸ le_rfl⟩
    exact hnot_xmid R₁.top (h0_unsat.2.2.2 R₁.top h1_unsat.2.2.1 hcont0)
      ⟨htop1_x ▸ hxhi_gt, htop1_x ▸ hxhi_lt⟩
  · have hbot1_x : R₁.bot.1 = R₁.xHi := (max_eq_left hgt1.le).symm
    have hcont0 : R₀.Contains R₁.bot :=
      ⟨hbot1_x ▸ hxhi_gt.le, hbot1_x ▸ hxhi_lt.le, htl_eq ▸ le_rfl, hth_eq ▸ h1_unsat.1.2.le⟩
    exact hnot_xmid R₁.bot (h0_unsat.2.2.2 R₁.bot h1_unsat.2.1 hcont0)
      ⟨hbot1_x ▸ hxhi_gt, hbot1_x ▸ hxhi_lt⟩

/-- Grid independence lemma: if `R₀, R₁ ∈ I` are independent unsatisfied rectangles over `X`,
`R₀.Contains r`, and `¬ R₁.Contains r`, then no point `(p.1, q.2)` with `p, q` among `R₀.bot`,
`R₀.top`, `r` lies in `R₁.InInterior`: these are the corners of `R₀`, the four edge-split points
`(R₀.xLo, r.2)`, `(R₀.xHi, r.2)`, `(r.1, R₀.tLo)`, `(r.1, R₀.tHi)`, and `r` itself. -/
private theorem not_grid_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {R₀ R₁ : Rect α β} (h0 : R₀ ∈ I) (h1 : R₁ ∈ I)
    {r : α × β} (hr0 : R₀.Contains r) (hr1 : ¬ R₁.Contains r) {p q : α × β}
    (hp : (p = R₀.bot ∨ p = R₀.top) ∨ p = r) (hq : (q = R₀.bot ∨ q = R₀.top) ∨ q = r) :
    ¬ R₁.InInterior (p.1, q.2) := by
  have hne : R₀ ≠ R₁ := fun h => hr1 (h ▸ hr0)
  have h01 := hI.2 R₀ h0 R₁ h1 hne
  have h10 := hI.2 R₁ h1 R₀ h0 hne.symm
  have h0_unsat := hI.1 R₀ h0
  have h1_unsat := hI.1 R₁ h1
  have hside_xLo : ¬ R₁.InInterior (R₀.xLo, r.2) :=
    not_xLo_split_inInterior hI h0 h1 hr0 hr1
  have hside_xHi : ¬ R₁.InInterior (R₀.xHi, r.2) := by
    have h := not_xLo_split_inInterior (independentRects_flipX hI)
      (Finset.mem_image_of_mem _ h0) (Finset.mem_image_of_mem _ h1)
      ((flipXRect_contains R₀ r).mpr hr0) (fun hc => hr1 ((flipXRect_contains R₁ r).mp hc))
    rwa [flipXRect_xLo,
      show (OrderDual.toDual R₀.xHi, (flipXPt r).2) = flipXPt (R₀.xHi, r.2) from rfl,
      flipXRect_inInterior] at h
  have hside_tLo : ¬ R₁.InInterior (r.1, R₀.tLo) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have hthi : R₁.tHi < r.2 := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hx1.le, hx2.le, ht1.le.trans hr0.2.2.1, hle⟩
    have hthi_lt : R₁.tHi < R₀.tHi := lt_of_lt_of_le hthi hr0.2.2.2
    have hthi_gt : R₀.tLo < R₁.tHi := ht2
    by_cases hxl1 : R₁.xLo < R₀.xLo
    · exact h01 (.inl ⟨hxl1, lt_of_le_of_lt hr0.1 hx2, ht1, ht2⟩)
    by_cases hxh1 : R₀.xHi < R₁.xHi
    · exact h01 (.inr (.inr (.inl ⟨lt_of_lt_of_le hx1 hr0.2.1, hxh1, ht1, ht2⟩)))
    by_cases hxl0 : R₀.xLo < R₁.xLo
    · exact h10 (.inr (.inl ⟨hxl0, lt_of_lt_of_le hx1 hr0.2.1, hthi_gt, hthi_lt⟩))
    by_cases hxh0 : R₁.xHi < R₀.xHi
    · exact h10 (.inr (.inr (.inr ⟨lt_of_le_of_lt hr0.1 hx2, hxh0, hthi_gt, hthi_lt⟩)))
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm (le_of_not_gt hxl1) (le_of_not_gt hxl0)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm (le_of_not_gt hxh0) (le_of_not_gt hxh1)
    have hcont0 : R₀.Contains R₁.top :=
      ⟨hxl_eq ▸ min_le_right _ _, hxh_eq ▸ le_max_right _ _, hthi_gt.le, hthi_lt.le⟩
    rcases h0_unsat.2.2.2 R₁.top h1_unsat.2.2.1 hcont0 with heq | heq
    · exact hthi_gt.ne (congrArg Prod.snd heq).symm
    · exact hthi_lt.ne (congrArg Prod.snd heq)
  have hside_tHi : ¬ R₁.InInterior (r.1, R₀.tHi) := by
    intro ⟨hx1, hx2, ht1, ht2⟩
    have htlo : r.2 < R₁.tLo := by
      by_contra hle; push Not at hle
      exact hr1 ⟨hx1.le, hx2.le, hle, hr0.2.2.2.trans ht2.le⟩
    have htlo_gt : R₀.tLo < R₁.tLo := lt_of_le_of_lt hr0.2.2.1 htlo
    have htlo_lt : R₁.tLo < R₀.tHi := ht1
    by_cases hxl1 : R₁.xLo < R₀.xLo
    · exact h01 (.inr (.inl ⟨hxl1, lt_of_le_of_lt hr0.1 hx2, ht1, ht2⟩))
    by_cases hxh1 : R₀.xHi < R₁.xHi
    · exact h01 (.inr (.inr (.inr ⟨lt_of_lt_of_le hx1 hr0.2.1, hxh1, ht1, ht2⟩)))
    by_cases hxl0 : R₀.xLo < R₁.xLo
    · exact h10 (.inl ⟨hxl0, lt_of_lt_of_le hx1 hr0.2.1, htlo_gt, htlo_lt⟩)
    by_cases hxh0 : R₁.xHi < R₀.xHi
    · exact h10 (.inr (.inr (.inl ⟨lt_of_le_of_lt hr0.1 hx2, hxh0, htlo_gt, htlo_lt⟩)))
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm (le_of_not_gt hxl1) (le_of_not_gt hxl0)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm (le_of_not_gt hxh0) (le_of_not_gt hxh1)
    have hcont0 : R₀.Contains R₁.bot :=
      ⟨hxl_eq ▸ min_le_left _ _, hxh_eq ▸ le_max_left _ _, htlo_gt.le, htlo_lt.le⟩
    rcases h0_unsat.2.2.2 R₁.bot h1_unsat.2.1 hcont0 with heq | heq
    · exact htlo_gt.ne (congrArg Prod.snd heq).symm
    · exact htlo_lt.ne (congrArg Prod.snd heq)
  intro hin
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact h01 (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, hin⟩)
  · have hx : p.1 = R₀.xLo ∨ p.1 = R₀.xHi := by
      simp only [Rect.xLo, Rect.xHi]
      rcases hp with rfl | rfl <;> rcases le_total R₀.bot.1 R₀.top.1 with h | h <;> simp [h]
    rcases hx with hx | hx <;> rw [hx, hq] at hin
    exacts [hside_xLo hin, hside_xHi hin]
  · rw [hp] at hin
    rcases hq with rfl | rfl
    exacts [hside_tLo hin, hside_tHi hin]
  · rw [hp, hq] at hin
    exact hr1 hin.contains

/-- Splitting `R₀ ∈ I` at a point `r ∉ X` of `R₀`: the rectangle `R` spanned by a point-corner of
`R₀` and `r` contains `r` as a point-corner, has its point-corners among `R₀.bot`, `R₀.top`, `r`,
lies inside `R₀`, and is unsatisfied in `insert r X`. -/
private theorem split_rect {X : Finset (α × β)} {I : Finset (Rect α β)} (hI : IndependentRects X I)
    {R₀ R : Rect α β} (h0 : R₀ ∈ I) {r : α × β} (hr : r ∉ X) (hr0 : R₀.Contains r)
    (hR : (R = ⟨R₀.bot, r⟩ ∧ R₀.bot.1 ≠ r.1 ∧ R₀.bot.2 < r.2) ∨
      (R = ⟨r, R₀.top⟩ ∧ r.1 ≠ R₀.top.1 ∧ r.2 < R₀.top.2)) :
    R.Contains r ∧ (r = R.bot ∨ r = R.top) ∧
      (∀ p, p = R.bot ∨ p = R.top → (p = R₀.bot ∨ p = R₀.top) ∨ p = r) ∧
      (∀ p, R.InInterior p → R₀.InInterior p) ∧ R.UnsatisfiedIn (Insert.insert r X) := by
  obtain ⟨-, hb0, ht0, hu0⟩ := hI.1 R₀ h0
  have hx : r.1 ∈ Set.uIcc R₀.bot.1 R₀.top.1 := ⟨hr0.1, hr0.2.1⟩
  have hbox : R₀.xLo ≤ R.xLo ∧ R.xHi ≤ R₀.xHi ∧ R₀.tLo ≤ R.tLo ∧ R.tHi ≤ R₀.tHi := by
    rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨h1, h2⟩ := Set.uIcc_subset_uIcc_iff_le'.1 (Set.uIcc_subset_uIcc_left hx)
      exact ⟨h1, h2, le_rfl, hr0.2.2.2⟩
    · obtain ⟨h1, h2⟩ := Set.uIcc_subset_uIcc_iff_le'.1 (Set.uIcc_subset_uIcc_right hx)
      exact ⟨h1, h2, hr0.2.2.1, le_rfl⟩
  have hsub : ∀ u, R.Contains u → R₀.Contains u := fun u hu =>
    ⟨hbox.1.trans hu.1, hu.2.1.trans hbox.2.1, hbox.2.2.1.trans hu.2.2.1, hu.2.2.2.trans hbox.2.2.2⟩
  have hint : ∀ p, R.InInterior p → R₀.InInterior p := fun p hp =>
    ⟨hbox.1.trans_lt hp.1, hp.2.1.trans_le hbox.2.1, hbox.2.2.1.trans_lt hp.2.2.1,
      hp.2.2.2.trans_le hbox.2.2.2⟩
  -- The point-corner of `R₀` other than the one `R` keeps would have to coincide with `r`.
  rcases hR with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine ⟨Rect.contains_top ⟨h1, h2⟩, .inr rfl,
      fun p hp => by rcases hp with rfl | rfl; exacts [.inl (.inl rfl), .inr rfl], hint, ⟨h1, h2⟩,
      Finset.mem_insert_of_mem hb0, Finset.mem_insert_self _ _, fun u hu hcu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huX
    · exact .inr rfl
    rcases hu0 u huX (hsub u hcu) with rfl | rfl
    · exact .inl rfl
    · exact (hr ((show r = R₀.top from Prod.ext (Set.eq_of_mem_uIcc_of_mem_uIcc' hx
        ⟨hcu.1, hcu.2.1⟩) (le_antisymm hr0.2.2.2 hcu.2.2.2)) ▸ huX)).elim
  · refine ⟨Rect.contains_bot ⟨h1, h2⟩, .inl rfl,
      fun p hp => by rcases hp with rfl | rfl; exacts [.inr rfl, .inl (.inr rfl)], hint, ⟨h1, h2⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht0, fun u hu hcu => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huX
    · exact .inl rfl
    rcases hu0 u huX (hsub u hcu) with rfl | rfl
    · exact (hr ((show r = R₀.bot from Prod.ext (Set.eq_of_mem_uIcc_of_mem_uIcc hx
        ⟨hcu.1, hcu.2.1⟩) (le_antisymm hcu.2.2.1 hr0.2.2.1)) ▸ huX)).elim
    · exact .inr rfl

/-- **Independent Rectangles Lower Bound** (after [DemaineHarmonIaconoKanePatrascu2009]):
for any finite subset `X ⊆ E` with `E` arborally satisfied and any independent set `I` of
unsatisfied rectangles over `X`, `I.card ≤ 12 * (E \ X).card`. -/
theorem card_independentRects_le {X E : Finset (α × β)} (hsub : X ⊆ E)
    (hE : ArborallySatisfied E) {I : Finset (Rect α β)} (hI : IndependentRects X I) :
    I.card ≤ 12 * (E \ X).card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, (E \ X).card = n := ⟨_, rfl⟩
  rw [hn]
  induction n generalizing X I with
  | zero =>
    have hEX : E ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    suffices I = ∅ by simp [this]
    refine Finset.eq_empty_of_forall_notMem fun R hRI => ?_
    obtain ⟨⟨hx, ht⟩, hbot, htop, hunsat⟩ := hI.1 R hRI
    obtain ⟨u, huE, hbox, hub, hut⟩ := hE R.bot (hsub hbot) R.top (hsub htop) hx ht.ne
    simp only [inBox, min_eq_left ht.le, max_eq_right ht.le] at hbox
    rcases hunsat u (hEX huE) hbox with rfl | rfl
    exacts [hub rfl, hut rfl]
  | succ n ih =>
    obtain ⟨r, hrEX⟩ : (E \ X).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hrE, hrX⟩ := Finset.mem_sdiff.mp hrEX
    let X' := Insert.insert r X
    have hn' : (E \ X').card = n := by
      rw [show E \ X' = (E \ X).erase r by
          ext u; simp [X', Finset.mem_sdiff, Finset.mem_erase]; tauto,
        Finset.card_erase_of_mem hrEX, hn, Nat.add_sub_cancel]
    -- Replace the rectangles `S ∋ r` by the rectangles `N` joining `r` to the point-corners of `S`
    -- strictly off the vertical line through `r`.
    let S := I.filter fun R => R.Contains r
    let S_ur := I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1
    let S_ul := I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1
    let PL := (S_ur.image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2
    let PR := (S_ur.image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2
    let QR := (S_ul.image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2
    let QL := (S_ul.image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2
    let N := (PL ∪ QR).image (fun p => Rect.mk p r) ∪ (PR ∪ QL).image (fun q => Rect.mk r q)
    let I' := (I \ S) ∪ N
    have hN : ∀ R ∈ N, ∃ R₀ ∈ I, R₀.Contains r ∧
        ((R = ⟨R₀.bot, r⟩ ∧ R₀.bot.1 ≠ r.1 ∧ R₀.bot.2 < r.2) ∨
          (R = ⟨r, R₀.top⟩ ∧ r.1 ≠ R₀.top.1 ∧ r.2 < R₀.top.2)) := by
      simp only [N, PL, PR, QR, QL, S_ur, S_ul, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter]
      rintro R (⟨p, (⟨⟨R₀, ⟨h0, hr0, -⟩, rfl⟩, h1, h2⟩ | ⟨⟨R₀, ⟨h0, hr0, -⟩, rfl⟩, h1, h2⟩), rfl⟩ |
        ⟨q, (⟨⟨R₀, ⟨h0, hr0, -⟩, rfl⟩, h1, h2⟩ | ⟨⟨R₀, ⟨h0, hr0, -⟩, rfl⟩, h1, h2⟩), rfl⟩)
      exacts [⟨R₀, h0, hr0, .inl ⟨rfl, h1.ne, h2⟩⟩, ⟨R₀, h0, hr0, .inl ⟨rfl, h1.ne', h2⟩⟩,
        ⟨R₀, h0, hr0, .inr ⟨rfl, h1.ne, h2⟩⟩, ⟨R₀, h0, hr0, .inr ⟨rfl, h1.ne', h2⟩⟩]
    have hold : ∀ R ∈ I \ S, R ∈ I ∧ ¬ R.Contains r := fun R hR => by
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, not_and] at hR
      exact ⟨hR.1, hR.2 hR.1⟩
    have hI' : IndependentRects X' I' := by
      refine ⟨fun R hR => ?_, fun R₁ hR₁ R₂ hR₂ hne => ?_⟩
      · rcases Finset.mem_union.mp hR with hR | hR
        · obtain ⟨hRI, hRr⟩ := hold R hR
          obtain ⟨hval, hb, ht, hu⟩ := hI.1 R hRI
          refine ⟨hval, Finset.mem_insert_of_mem hb, Finset.mem_insert_of_mem ht,
            fun u hu' hc => ?_⟩
          rcases Finset.mem_insert.mp hu' with rfl | huX
          exacts [(hRr hc).elim, hu u huX hc]
        · obtain ⟨R₀, h0, hr0, hR'⟩ := hN R hR
          exact (split_rect hI h0 hrX hr0 hR').2.2.2.2
      rw [Rect.hasCornerInInterior_iff]
      rintro ⟨p, q, hp, hq, hin⟩
      rcases Finset.mem_union.mp hR₁ with h1 | h1 <;> rcases Finset.mem_union.mp hR₂ with h2 | h2
      · exact hI.2 R₁ (hold R₁ h1).1 R₂ (hold R₂ h2).1 hne
          (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, hin⟩)
      · -- `R₁` old, `R₂` new inside `R₀ ∈ S`: the corner of `R₁` lies inside `R₀`.
        obtain ⟨R₀, h0, hr0, hR'⟩ := hN R₂ h2
        obtain ⟨h1I, h1r⟩ := hold R₁ h1
        exact hI.2 R₁ h1I R₀ h0 (fun h => h1r (h ▸ hr0)) (Rect.hasCornerInInterior_iff.2
          ⟨p, q, hp, hq, (split_rect hI h0 hrX hr0 hR').2.2.2.1 _ hin⟩)
      · -- `R₁` new from `R₀ ∋ r`, `R₂` old with `r ∉ R₂`: the corner lies on the grid of `R₀, r`.
        obtain ⟨R₀, h0, hr0, hR'⟩ := hN R₁ h1
        obtain ⟨h2I, h2r⟩ := hold R₂ h2
        obtain ⟨-, -, hgrid, -⟩ := split_rect hI h0 hrX hr0 hR'
        exact not_grid_inInterior hI h0 h2I hr0 h2r (hgrid p hp) (hgrid q hq) hin
      · -- Both new: `r` is a point-corner of both, so a corner of `R₁` inside `R₂` avoids the
        -- axes through `r`, hence is the other point-corner of `R₁`, which lies in `X'`.
        obtain ⟨R₀, h0, hr0, hR'⟩ := hN R₁ h1
        obtain ⟨-, hr1, -, -, h1u⟩ := split_rect hI h0 hrX hr0 hR'
        obtain ⟨R₀', h0', hr0', hR''⟩ := hN R₂ h2
        obtain ⟨-, hr2, -, -, h2u⟩ := split_rect hI h0' hrX hr0' hR''
        by_cases hpq : p = q
        · subst hpq
          exact Rect.not_inInterior_of_unsat h2u
            (by rcases hp with rfl | rfl; exacts [h1u.2.1, h1u.2.2.1]) hin
        obtain ⟨hx, ht⟩ := hin.ne_of_corner hr2
        have : p = r ∨ q = r := by
          rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr1 with h | h <;>
            first | exact absurd rfl hpq | exact .inl h.symm | exact .inr h.symm
        rcases this with h | h
        exacts [hx (by simp [h]), ht (by simp [h])]
    -- Count: `I'.card = (I \ S).card + N.card`, and splitting loses at most `12` rectangles.
    have hdisj_old : Disjoint (I \ S) N := Finset.disjoint_left.mpr fun R hOld hNew => by
      obtain ⟨R₀, h0, hr0, hR'⟩ := hN R hNew
      exact (hold R hOld).2 (split_rect hI h0 hrX hr0 hR').1
    have hdPL : Disjoint PL QR := Finset.disjoint_left.mpr fun p h h' =>
      lt_asymm (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h').2.1
    have hdPR : Disjoint PR QL := Finset.disjoint_left.mpr fun p h h' =>
      lt_asymm (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h').2.1
    have hdN : Disjoint ((PL ∪ QR).image fun p => Rect.mk p r)
        ((PR ∪ QL).image fun q => Rect.mk r q) := Finset.disjoint_left.mpr fun R h h' => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h'
      have hp2 : p.2 < r.2 := by
        rcases Finset.mem_union.mp hp with hp | hp <;> exact (Finset.mem_filter.mp hp).2.2
      exact hp2.ne (congrArg (fun R : Rect α β => R.bot.2) hq).symm
    have hN_card : N.card = PL.card + QR.card + (PR.card + QL.card) := by
      simp only [N]
      rw [Finset.card_union_of_disjoint hdN,
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.bot h,
        Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.top h,
        Finset.card_union_of_disjoint hdPL, Finset.card_union_of_disjoint hdPR]
    have hS_sub : S ⊆ S_ur ∪ S_ul := by
      intro R hRS
      obtain ⟨hRI, hRr⟩ := Finset.mem_filter.mp hRS
      rcases lt_or_gt_of_ne (hI.1 R hRI).1.1 with hlt | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hRI, hRr, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hRI, hRr, hgt⟩)
    have h1 : S_ur.card ≤ PL.card + PR.card + 6 := by convert card_upRight_hit_le hI hrX
    have h2 : S_ul.card ≤ QR.card + QL.card + 6 := by convert card_upLeft_hit_le hI hrX
    have h3 := (Finset.card_le_card hS_sub).trans (Finset.card_union_le S_ur S_ul)
    have h4 : (I \ S).card + S.card = I.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I)
    have h5 : I'.card = (I \ S).card + N.card := Finset.card_union_of_disjoint hdisj_old
    have := ih (Finset.insert_subset hrE hsub) hI' hn'
    omega

end IndependentRectangles

/-! ### Wilber's Second Lower Bound (Funnel Bound) -/

section WilberSecond

variable {α : Type*} [LinearOrder α]

/-- Backward funnel scan for target key `x` over reversed history entries `(key, idx)` strictly
before the previous access of `x`, recording `(key, idx, isRight)` whenever a key strictly
tightens the enclosing open interval `(lo, hi)` around `x`. -/
@[expose] def funnelScan (x : α) (lo hi : Option α) :
    List (α × ℕ) → List (α × ℕ × Bool)
  | [] => []
  | (y, idx) :: rest =>
      if y = x then []
      else if y < x then
        if lo.all (· < y) then (y, idx, false) :: funnelScan x (some y) hi rest
        else funnelScan x lo hi rest
      else
        if hi.all (y < ·) then (y, idx, true) :: funnelScan x lo (some y) rest
        else funnelScan x lo hi rest

/-- Backward funnel sequence of access `j` in `xs`, scanning `j - 1, j - 2, …` down to the
previous access of `xs[j]`. -/
@[expose] def funnelOf (xs : List α) (j : Fin xs.length) : List (α × ℕ × Bool) :=
  funnelScan xs[j] none none ((xs.take j.val).zipIdx.reverse)

/-- Number of left/right alternations in the funnel of access `j` ([Wilber1989]). -/
@[expose] def funnelAlter (xs : List α) (j : Fin xs.length) : ℕ :=
  alternations ((funnelOf xs j).map fun (_, _, isRight) => isRight)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]): sum of `funnelAlter xs j`
across all accesses `j` in `xs`. -/
@[expose] def wilberSecond (xs : List α) : ℕ :=
  ∑ j : Fin xs.length, funnelAlter xs j

/-- Structural invariant characterizing every adjacent pair in `funnelScan`: given a suffix of
`((xs.take j).zipIdx.reverse)` covering indices `0, …, k - 1` (in reverse order), where `lo` is
the maximum key `< xs[j]` accessed in `[k, j)` (if any) and `hi` is the minimum key `> xs[j]`
accessed in `[k, j)` (if any), with no access to `xs[j]` in `[k, j)`. -/
private structure FunnelWindow (xs : List α) (j : Fin xs.length) (k : ℕ)
    (lo hi : Option α) : Prop where
  hk_le : k ≤ j.val
  no_eq : ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  lo_spec : (lo = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
      ¬ xs[t]'(lt_trans ht j.isLt) < xs[j]) ∧
    ∀ a, lo = some a → a < xs[j] ∧
      (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = a) ∧
      (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) < xs[j] →
        xs[t]'(lt_trans ht j.isLt) ≤ a)
  hi_spec : (hi = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) →
      ¬ xs[j] < xs[t]'(lt_trans ht j.isLt)) ∧
    ∀ b, hi = some b → xs[j] < b ∧
      (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = b) ∧
      (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[j] < xs[t]'(lt_trans ht j.isLt) →
        b ≤ xs[t]'(lt_trans ht j.isLt))

/-- Every adjacent alternating pair `(y₁, s₁, b₁)` followed by `(y₂, s₂, b₂)` in `funnelScan`
satisfies the exact funnel window properties needed to construct an independent unsatisfied
rectangle. -/
private structure AltPairSpec (xs : List α) (j : Fin xs.length)
    (e₁ e₂ : α × ℕ × Bool) : Prop where
  hs₂_lt_s₁ : e₂.2.1 < e₁.2.1
  hs₁_lt_j : e₁.2.1 < j.val
  hy₁ : xs[e₁.2.1]'(lt_trans hs₁_lt_j j.isLt) = e₁.1
  hy₂ : xs[e₂.2.1]'(lt_trans (lt_trans hs₂_lt_s₁ hs₁_lt_j) j.isLt) = e₂.1
  hside_ne : e₁.2.2 ≠ e₂.2.2
  hside₁ : (e₁.2.2 = false → e₁.1 < xs[j]) ∧ (e₁.2.2 = true → xs[j] < e₁.1)
  hside₂ : (e₂.2.2 = false → e₂.1 < xs[j]) ∧ (e₂.2.2 = true → xs[j] < e₂.1)
  hno_eq : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  hno_mid : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) →
    ¬ (min e₁.1 e₂.1 < xs[t]'(lt_trans ht j.isLt) ∧
        xs[t]'(lt_trans ht j.isLt) < max e₁.1 e₂.1)
  hno_y₂ : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ e₂.1
  hskip_left : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < e₁.2.1) →
    xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), e₂.2.1 < t → (ht : t < e₁.2.1) →
    xs[j] < xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans (lt_trans ht hs₁_lt_j) j.isLt)

omit [LinearOrder α] in
private theorem take_zipIdx_reverse_succ (xs : List α) {k : ℕ} (hk : k < xs.length) :
    ((xs.take (k + 1)).zipIdx).reverse = (xs[k], k) :: ((xs.take k).zipIdx).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.zipIdx_append,
    List.reverse_append]
  have hlen : (xs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
  simp [hlen]

private theorem FunnelWindow.step_no_eq {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (heq : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) ≠ xs[j]) :
    ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j] := by
  intro t ht1 ht2
  rcases eq_or_lt_of_le ht1 with rfl | hlt_t
  · exact heq
  · exact hw.no_eq t (by omega) ht2

private theorem FunnelWindow.step_hi_of_lt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hlt : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) < xs[j]) :
    (hi = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → ¬ xs[j] < xs[t]'(lt_trans ht j.isLt)) ∧
      ∀ b, hi = some b → xs[j] < b ∧
        (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = b) ∧
        (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[j] < xs[t]'(lt_trans ht j.isLt) →
          b ≤ xs[t]'(lt_trans ht j.isLt)) := by
  refine ⟨fun hhi_n t ht1 ht2 => ?_, fun b hb => ?_⟩
  · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
    · exact not_lt_of_gt hlt
    · exact hw.hi_spec.1 hhi_n t (by omega) ht2
  · obtain ⟨hb_gt, ⟨tb, htb1, htb2, htb_eq⟩, hb_min⟩ := hw.hi_spec.2 b hb
    refine ⟨hb_gt, ⟨tb, by omega, htb2, htb_eq⟩, fun t ht1 ht2 htx => ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hlt_t
    · exact (lt_asymm hlt htx).elim
    · exact hb_min t (by omega) ht2 htx

private theorem FunnelWindow.step_lo_of_gt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hgt : xs[j] < xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le))) :
    (lo = none → ∀ (t : ℕ), k ≤ t → (ht : t < j.val) → ¬ xs[t]'(lt_trans ht j.isLt) < xs[j]) ∧
      ∀ a, lo = some a → a < xs[j] ∧
        (∃ (t : ℕ) (_ : k ≤ t) (ht : t < j.val), xs[t]'(lt_trans ht j.isLt) = a) ∧
        (∀ (t : ℕ), k ≤ t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) < xs[j] →
          xs[t]'(lt_trans ht j.isLt) ≤ a) := by
  refine ⟨fun hlo_n t ht1 ht2 => ?_, fun a ha => ?_⟩
  · rcases eq_or_lt_of_le ht1 with rfl | hlt_t
    · exact not_lt_of_gt hgt
    · exact hw.lo_spec.1 hlo_n t (by omega) ht2
  · obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha
    refine ⟨ha_lt, ⟨ta, by omega, hta2, hta_eq⟩, fun t ht1 ht2 htx => ?_⟩
    rcases eq_or_lt_of_le ht1 with rfl | hlt_t
    · exact (lt_asymm hgt htx).elim
    · exact ha_max t (by omega) ht2 htx

/-- Specification of the first entry emitted by `funnelScan` from a valid `FunnelWindow`. -/
private theorem funnelScan_head_spec (xs : List α) (j : Fin xs.length) :
    ∀ (k : ℕ) (lo hi : Option α) (hw : FunnelWindow xs j k lo hi)
      (e : α × ℕ × Bool) (rest : List (α × ℕ × Bool)),
      funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e :: rest →
      ∃ (he_lt : e.2.1 < k),
      xs[e.2.1]'(lt_of_lt_of_le he_lt (hw.hk_le.trans j.isLt.le)) = e.1 ∧
      (e.2.2 = false → e.1 < xs[j] ∧ (∀ a, lo = some a → a < e.1)) ∧
      (e.2.2 = true → xs[j] < e.1 ∧ (∀ b, hi = some b → e.1 < b)) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) < xs[j] →
        ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
          xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
          xs[t']'(lt_trans ht' j.isLt) < xs[j]) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        xs[j] < xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) →
        ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val), xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
          xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le))) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) →
        (e.2.2 = false → xs[t]'(lt_trans ht j.isLt) < xs[j] →
          xs[t]'(lt_trans ht j.isLt) < e.1) ∧
        (e.2.2 = true → xs[j] < xs[t]'(lt_trans ht j.isLt) →
          e.1 < xs[t]'(lt_trans ht j.isLt))) ∧
      (∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
        (xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) < xs[j] →
          ∀ a, lo = some a → xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) ≤ a) ∧
        (xs[j] < xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)) →
          ∀ b, hi = some b → b ≤ xs[t]'(lt_of_lt_of_le ht (hw.hk_le.trans j.isLt.le)))) ∧
      (e.2.2 = false → FunnelWindow xs j e.2.1 (some e.1) hi ∧
        rest = funnelScan xs[j] (some e.1) hi ((xs.take e.2.1).zipIdx.reverse)) ∧
      (e.2.2 = true → FunnelWindow xs j e.2.1 lo (some e.1) ∧
        rest = funnelScan xs[j] lo (some e.1) ((xs.take e.2.1).zipIdx.reverse)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi _ e rest h
    simp [funnelScan] at h
  | succ k ih =>
    intro lo hi hw e rest h
    have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
    rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
    by_cases heq : xs[k] = xs[j]
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h
      by_cases hlt : xs[k] < xs[j]
      · simp only [hlt, ↓reduceIte] at h
        by_cases hlo : lo.all (· < xs[k])
        · simp only [hlo, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have hlo_lt : ∀ a, lo = some a → a < xs[k] := by
            intro a ha; subst ha; simpa using hlo
          have hprev_lt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
              xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) < xs[k] := by
            intro t ht1 ht2 htx
            cases hlo_eq : lo with
            | none => exact (hw.lo_spec.1 hlo_eq t (by omega) ht2 htx).elim
            | some a =>
              exact lt_of_le_of_lt ((hw.lo_spec.2 a hlo_eq).2.2 t (by omega) ht2 htx)
                (hlo_lt a hlo_eq)
          have hw_next : FunnelWindow xs j k (some xs[k]) hi := by
            refine ⟨by have := hw.hk_le; omega, hw.step_no_eq heq,
              ⟨by simp, fun a ha => ?_⟩, hw.step_hi_of_lt hlt⟩
            obtain rfl := Option.some.inj ha
            refine ⟨hlt, ⟨k, le_rfl, by have := hw.hk_le; omega, rfl⟩, fun t ht1 ht2 htx => ?_⟩
            rcases eq_or_lt_of_le ht1 with rfl | hlt_t
            · exact le_rfl
            · exact (hprev_lt t hlt_t ht2 htx).le
          refine ⟨Nat.lt_succ_self k, rfl, fun _ => ⟨hlt, hlo_lt⟩, fun hf => Bool.noConfusion hf,
            fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 => ⟨fun _ htx => hprev_lt t ht1 ht2 htx, fun hf => Bool.noConfusion hf⟩,
            fun t ht1 ht2 => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun _ => ⟨hw_next, rfl⟩, fun hf => Bool.noConfusion hf⟩
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h
          have hlo_some : ∃ a, lo = some a ∧ xs[k] ≤ a := by
            cases hlo_eq : lo with
            | none => simp [hlo_eq] at hlo
            | some a =>
              simp only [hlo_eq, Option.all_some, decide_eq_true_eq, not_lt] at hlo
              exact ⟨a, rfl, hlo⟩
          obtain ⟨a, ha_eq, hka⟩ := hlo_some
          obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha_eq
          have hw_next : FunnelWindow xs j k lo hi := by
            refine ⟨by have := hw.hk_le; omega, hw.step_no_eq heq,
              ⟨fun h' => by simp [ha_eq] at h', fun a' ha' => ?_⟩, hw.step_hi_of_lt hlt⟩
            rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'
            refine ⟨ha_lt, ⟨ta, by omega, hta2, hta_eq⟩, fun t ht1 ht2 htx => ?_⟩
            rcases eq_or_lt_of_le ht1 with rfl | hlt_t
            · exact hka
            · exact ha_max t (by omega) ht2 htx
          obtain ⟨he_lt, he_val, hsF, hsT, hno, hskL, hskR, hstrict, hskipB, hwF, hwT⟩ :=
            ih lo hi hw_next e rest h
          refine ⟨Nat.lt_succ_of_lt he_lt, he_val, hsF, hsT, hno, fun t ht1 ht2 htx => ?_,
            fun t ht1 ht2 htx => ?_, hstrict, fun t ht1 ht2 => ?_, hwF, hwT⟩
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨ta, by omega, hta2, hta_eq.symm ▸ hka, hta_eq.symm ▸ ha_lt⟩
            · exact hskL t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact (lt_asymm hlt htx).elim
            · exact hskR t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨fun _ a' ha' => by
                  rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'; exact hka,
                fun hgt _ _ => (lt_asymm hlt hgt).elim⟩
            · exact hskipB t ht1 hlt_t
      · simp only [hlt, ↓reduceIte] at h
        have hgt : xs[j] < xs[k] := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        by_cases hhi : hi.all (xs[k] < ·)
        · simp only [hhi, ↓reduceIte] at h
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          have hhi_gt : ∀ b, hi = some b → xs[k] < b := by
            intro b hb; subst hb; simpa using hhi
          have hprev_gt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
              xs[j] < xs[t]'(lt_trans ht j.isLt) → xs[k] < xs[t]'(lt_trans ht j.isLt) := by
            intro t ht1 ht2 htx
            cases hhi_eq : hi with
            | none => exact (hw.hi_spec.1 hhi_eq t (by omega) ht2 htx).elim
            | some b =>
              exact lt_of_lt_of_le (hhi_gt b hhi_eq)
                ((hw.hi_spec.2 b hhi_eq).2.2 t (by omega) ht2 htx)
          have hw_next : FunnelWindow xs j k lo (some xs[k]) := by
            refine ⟨by have := hw.hk_le; omega, hw.step_no_eq heq,
              hw.step_lo_of_gt hgt, ⟨by simp, fun b hb => ?_⟩⟩
            obtain rfl := Option.some.inj hb
            refine ⟨hgt, ⟨k, le_rfl, by have := hw.hk_le; omega, rfl⟩, fun t ht1 ht2 htx => ?_⟩
            rcases eq_or_lt_of_le ht1 with rfl | hlt_t
            · exact le_rfl
            · exact (hprev_gt t hlt_t ht2 htx).le
          refine ⟨Nat.lt_succ_self k, rfl, fun hf => Bool.noConfusion hf, fun _ => ⟨hgt, hhi_gt⟩,
            fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun t ht1 ht2 => ⟨fun hf => Bool.noConfusion hf, fun _ htx => hprev_gt t ht1 ht2 htx⟩,
            fun t ht1 ht2 => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
            fun hf => Bool.noConfusion hf, fun _ => ⟨hw_next, rfl⟩⟩
        · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
          have hhi_some : ∃ b, hi = some b ∧ b ≤ xs[k] := by
            cases hhi_eq : hi with
            | none => simp [hhi_eq] at hhi
            | some b =>
              simp only [hhi_eq, Option.all_some, decide_eq_true_eq, not_lt] at hhi
              exact ⟨b, rfl, hhi⟩
          obtain ⟨b, hb_eq, hbk⟩ := hhi_some
          obtain ⟨hb_gt, ⟨tb, htb1, htb2, htb_eq⟩, hb_min⟩ := hw.hi_spec.2 b hb_eq
          have hw_next : FunnelWindow xs j k lo hi := by
            refine ⟨by have := hw.hk_le; omega, hw.step_no_eq heq,
              hw.step_lo_of_gt hgt, ⟨fun h' => by simp [hb_eq] at h', fun b' hb' => ?_⟩⟩
            rw [hb_eq] at hb'; obtain rfl := Option.some.inj hb'
            refine ⟨hb_gt, ⟨tb, by omega, htb2, htb_eq⟩, fun t ht1 ht2 htx => ?_⟩
            rcases eq_or_lt_of_le ht1 with rfl | hlt_t
            · exact hbk
            · exact hb_min t (by omega) ht2 htx
          obtain ⟨he_lt, he_val, hsF, hsT, hno, hskL, hskR, hstrict, hskipB, hwF, hwT⟩ :=
            ih lo hi hw_next e rest h
          refine ⟨Nat.lt_succ_of_lt he_lt, he_val, hsF, hsT, hno, fun t ht1 ht2 htx => ?_,
            fun t ht1 ht2 htx => ?_, hstrict, fun t ht1 ht2 => ?_, hwF, hwT⟩
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact (hlt htx).elim
            · exact hskL t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨tb, by omega, htb2, htb_eq.symm ▸ hb_gt, htb_eq.symm ▸ hbk⟩
            · exact hskR t ht1 hlt_t htx
          · rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | hlt_t
            · exact ⟨fun hlt' _ _ => (hlt hlt').elim,
                fun _ b' hb' => by rw [hb_eq] at hb'; obtain rfl := Option.some.inj hb'; exact hbk⟩
            · exact hskipB t ht1 hlt_t

/-- Every adjacent alternating pair in `funnelScan` from a valid `FunnelWindow` satisfies
`AltPairSpec`. -/
private theorem funnelScan_adj_altPairSpec (xs : List α) (j : Fin xs.length) :
    ∀ (k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (i : ℕ) (hi1 : i + 1 < (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse)).length),
      ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega)).2.2 ≠
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1].2.2 →
      AltPairSpec xs j
        ((funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i]'(by omega))
        (funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse))[i + 1] := by
  have haux : ∀ (i k : ℕ) (lo hi : Option α) (_hw : FunnelWindow xs j k lo hi)
      (L : List (α × ℕ × Bool)) (_hL : funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = L)
      (hi1 : i + 1 < L.length),
      (L[i]'(by omega)).2.2 ≠ L[i + 1].2.2 → AltPairSpec xs j (L[i]'(by omega)) L[i + 1] := by
    intro i
    induction i with
    | zero =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₁ rest =>
        cases rest with
        | nil => simp at hi1
        | cons e₂ rest' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hne ⊢
          obtain ⟨hs1_lt, hy1, hs1F, hs1T, hno1, _, _, hstr1, _, hw1F, hw1T⟩ :=
            funnelScan_head_spec xs j k lo hi hw e₁ (e₂ :: rest') hL
          cases hb1 : e₁.2.2 with
          | false =>
            have hb2 : e₂.2.2 = true := by
              cases hb2' : e₂.2.2
              · exact (hne (hb1.trans hb2'.symm)).elim
              · rfl
            obtain ⟨hw1, hrest⟩ := hw1F hb1
            obtain ⟨hs2_lt, hy2, _, hs2T, hno2, hskL, hskR, hstr2, hskipB2, _, _⟩ :=
              funnelScan_head_spec xs j e₁.2.1 (some e₁.1) hi hw1 e₂ rest' hrest.symm
            have h1lt : e₁.1 < xs[j] := (hs1F hb1).1
            have h2gt : xs[j] < e₂.1 := (hs2T hb2).1
            have hmin : min e₁.1 e₂.1 = e₁.1 := min_eq_left (lt_trans h1lt h2gt).le
            have hmax : max e₁.1 e₂.1 = e₂.1 := max_eq_right (lt_trans h1lt h2gt).le
            refine ⟨hs2_lt, lt_of_lt_of_le hs1_lt hw.hk_le, hy1, hy2, hne,
              ⟨fun _ => h1lt, fun h => Bool.noConfusion (hb1.symm.trans h)⟩,
              ⟨fun h => Bool.noConfusion (hb2.symm.trans h), fun _ => h2gt⟩, hno2,
              fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_, fun t ht1 ht2 heq2 => ?_, hskL, hskR⟩
            · rw [hmin] at hlo_t; rw [hmax] at hhi_t
              rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
              · rcases lt_trichotomy t e₁.2.1 with hts | rfl | hst
                · exact not_le_of_gt hlo_t ((hskipB2 t ht1 hts).1 htx e₁.1 rfl)
                · exact hlo_t.ne hy1.symm
                · exact not_le_of_gt hlo_t ((hstr1 t hst ht2).1 hb1 htx).le
              · exact hno2 t ht1 ht2 heq
              · exact not_lt_of_gt hhi_t ((hstr2 t ht1 ht2).2 hb2 hxt)
            · have hxt : xs[j] < xs[t]'(lt_trans ht2 j.isLt) := heq2.symm ▸ h2gt
              exact (heq2 ▸ (hstr2 t ht1 ht2).2 hb2 hxt).ne rfl
          | true =>
            have hb2 : e₂.2.2 = false := by
              cases hb2' : e₂.2.2
              · rfl
              · exact (hne (hb1.trans hb2'.symm)).elim
            obtain ⟨hw1, hrest⟩ := hw1T hb1
            obtain ⟨hs2_lt, hy2, hs2F, _, hno2, hskL, hskR, hstr2, hskipB2, _, _⟩ :=
              funnelScan_head_spec xs j e₁.2.1 lo (some e₁.1) hw1 e₂ rest' hrest.symm
            have h1gt : xs[j] < e₁.1 := (hs1T hb1).1
            have h2lt : e₂.1 < xs[j] := (hs2F hb2).1
            have hmin : min e₁.1 e₂.1 = e₂.1 := min_eq_right (lt_trans h2lt h1gt).le
            have hmax : max e₁.1 e₂.1 = e₁.1 := max_eq_left (lt_trans h2lt h1gt).le
            refine ⟨hs2_lt, lt_of_lt_of_le hs1_lt hw.hk_le, hy1, hy2, hne,
              ⟨fun h => Bool.noConfusion (hb1.symm.trans h), fun _ => h1gt⟩,
              ⟨fun _ => h2lt, fun h => Bool.noConfusion (hb2.symm.trans h)⟩, hno2,
              fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_, fun t ht1 ht2 heq2 => ?_, hskL, hskR⟩
            · rw [hmin] at hlo_t; rw [hmax] at hhi_t
              rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
              · exact not_lt_of_gt hlo_t ((hstr2 t ht1 ht2).1 hb2 htx)
              · exact hno2 t ht1 ht2 heq
              · rcases lt_trichotomy t e₁.2.1 with hts | rfl | hst
                · exact not_le_of_gt hhi_t ((hskipB2 t ht1 hts).2 hxt e₁.1 rfl)
                · exact hhi_t.ne hy1
                · exact not_le_of_gt hhi_t ((hstr1 t hst ht2).2 hb1 hxt).le
            · have htx : xs[t]'(lt_trans ht2 j.isLt) < xs[j] := heq2.symm ▸ h2lt
              exact (heq2 ▸ (hstr2 t ht1 ht2).1 hb2 htx).ne rfl
    | succ i ih =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₀ rest =>
        obtain ⟨_, _, _, _, _, _, _, _, _, hwF, hwT⟩ :=
          funnelScan_head_spec xs j k lo hi hw e₀ rest hL
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
        simp only [List.getElem_cons_succ] at hne ⊢
        cases hb0 : e₀.2.2 with
        | false =>
          obtain ⟨hw0, hrest⟩ := hwF hb0
          exact ih e₀.2.1 (some e₀.1) hi hw0 rest hrest.symm hi1 hne
        | true =>
          obtain ⟨hw0, hrest⟩ := hwT hb0
          exact ih e₀.2.1 lo (some e₀.1) hw0 rest hrest.symm hi1 hne
  exact fun k lo hi hw i hi1 hne => haux i k lo hi hw _ rfl hi1 hne

/-- Refined alternating-pair rectangle where the upper time `v` is the earliest occurrence of
`y₁` in `(u, s₁]`, guaranteeing no point of `accessPoints xs` lies anywhere in `□(R)` except its
two point-corners. -/
private structure FunnelRectWitness (xs : List α) (j : Fin xs.length)
    (R : Rect α (Fin xs.length)) : Prop where
  hv_lt_j : R.top.2.val < j.val
  hvalid : R.Valid
  hbot_eq : xs[R.bot.2] = R.bot.1
  htop_eq : xs[R.top.2] = R.top.1
  hxj_mid : R.xLo < xs[j] ∧ xs[j] < R.xHi
  hunsat : R.UnsatisfiedIn (accessPoints xs)
  hchimney : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    ¬ (R.xLo < xs[t]'(lt_trans ht j.isLt) ∧ xs[t]'(lt_trans ht j.isLt) < R.xHi)
  hno_bot_later : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < j.val) →
    xs[t]'(lt_trans ht j.isLt) ≠ R.bot.1
  hskip_left : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[t]'(lt_trans ht R.top.2.isLt) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_trans ht R.top.2.isLt) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskip_right : ∀ (t : ℕ), R.bot.2.val < t → (ht : t < R.top.2.val) →
    xs[j] < xs[t]'(lt_trans ht R.top.2.isLt) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_trans ht R.top.2.isLt)

/-- Build the refined rectangle from any `AltPairSpec`. -/
private theorem exists_funnelRectWitness {xs : List α} {j : Fin xs.length}
    {e₁ e₂ : α × ℕ × Bool} (h : AltPairSpec xs j e₁ e₂) :
    ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs j R ∧
      R.bot = (e₂.1, ⟨e₂.2.1, by have := h.hs₂_lt_s₁; have := h.hs₁_lt_j; omega⟩) := by
  classical
  let cands : Finset (Fin xs.length) := Finset.univ.filter fun t =>
    e₂.2.1 < t.val ∧ t.val ≤ e₁.2.1 ∧ xs[t] = e₁.1
  have hcands_ne : cands.Nonempty :=
    ⟨⟨e₁.2.1, by have := h.hs₁_lt_j; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.hs₂_lt_s₁, le_rfl, h.hy₁⟩⟩
  let v := cands.min' hcands_ne
  have hv_mem := Finset.mem_filter.mp (Finset.min'_mem cands hcands_ne)
  have hv_gt : e₂.2.1 < v.val := hv_mem.2.1
  have hv_le : v.val ≤ e₁.2.1 := hv_mem.2.2.1
  have hv_eq : xs[v] = e₁.1 := hv_mem.2.2.2
  let u : Fin xs.length := ⟨e₂.2.1, by have := h.hs₂_lt_s₁; have := h.hs₁_lt_j; omega⟩
  let R : Rect α (Fin xs.length) := ⟨(e₂.1, u), (e₁.1, v)⟩
  have hx_ne : e₂.1 ≠ e₁.1 := by
    cases hb1 : e₁.2.2
    · have hb2 : e₂.2.2 = true := by
        cases hb2' : e₂.2.2 <;> [exact (h.hside_ne (hb1.trans hb2'.symm)).elim; rfl]
      exact (lt_trans (h.hside₁.1 hb1) (h.hside₂.2 hb2)).ne'
    · have hb2 : e₂.2.2 = false := by
        cases hb2' : e₂.2.2 <;> [rfl; exact (h.hside_ne (hb1.trans hb2'.symm)).elim]
      exact (lt_trans (h.hside₂.1 hb2) (h.hside₁.2 hb1)).ne
  have hxj : R.xLo < xs[j] ∧ xs[j] < R.xHi := by
    simp only [R, Rect.xLo, Rect.xHi]
    cases hb1 : e₁.2.2
    · have hb2 : e₂.2.2 = true := by
        cases hb2' : e₂.2.2 <;> [exact (h.hside_ne (hb1.trans hb2'.symm)).elim; rfl]
      have h1 := h.hside₁.1 hb1; have h2 := h.hside₂.2 hb2
      rw [min_eq_right (lt_trans h1 h2).le, max_eq_left (lt_trans h1 h2).le]
      exact ⟨h1, h2⟩
    · have hb2 : e₂.2.2 = false := by
        cases hb2' : e₂.2.2 <;> [rfl; exact (h.hside_ne (hb1.trans hb2'.symm)).elim]
      have h1 := h.hside₁.2 hb1; have h2 := h.hside₂.1 hb2
      rw [min_eq_left (lt_trans h2 h1).le, max_eq_right (lt_trans h2 h1).le]
      exact ⟨h2, h1⟩
  have hv_min : ∀ (t : ℕ), e₂.2.1 < t → (ht2 : t < v.val) →
      xs[t]'(lt_trans ht2 v.isLt) ≠ e₁.1 := by
    intro t ht1 ht2 heqt
    let tf : Fin xs.length := ⟨t, lt_trans ht2 v.isLt⟩
    have htf : tf ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht1, le_trans (Nat.le_of_lt ht2) hv_le, heqt⟩
    have hle := Finset.min'_le cands tf htf
    exact not_le_of_gt ht2 hle
  have hunsat : R.UnsatisfiedIn (accessPoints xs) := by
    refine ⟨⟨hx_ne, Fin.lt_def.mpr hv_gt⟩,
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [R, u, h.hy₂]⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, by simp [R, hv_eq]⟩,
      fun p hp hcp => ?_⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    have ht_lo : u.val ≤ t.val := hcp.2.2.1
    have ht_hi : t.val ≤ v.val := hcp.2.2.2
    rcases eq_or_lt_of_le ht_lo with htu | htu
    · left; have : t = u := Fin.ext htu.symm; subst this; exact Prod.ext h.hy₂ rfl
    rcases eq_or_lt_of_le ht_hi with htv | htv
    · right; have : t = v := Fin.ext htv; subst this; exact Prod.ext hv_eq rfl
    have ht_j : t.val < j.val := lt_of_lt_of_le htv (hv_le.trans h.hs₁_lt_j.le)
    have h1 : R.xLo ≤ xs[t] := hcp.1
    have h2 : xs[t] ≤ R.xHi := hcp.2.1
    rcases eq_or_lt_of_le h1 with hlo_eq | hlo_lt
    · have : xs[t] = e₁.1 ∨ xs[t] = e₂.1 := by
        simp only [R, Rect.xLo, min_def] at hlo_eq
        split_ifs at hlo_eq <;> [exact .inr hlo_eq.symm; exact .inl hlo_eq.symm]
      rcases this with h_e1 | h_e2
      · exact (hv_min t.val htu htv h_e1).elim
      · exact (h.hno_y₂ t.val htu ht_j h_e2).elim
    rcases eq_or_lt_of_le h2 with hhi_eq | hhi_lt
    · have : xs[t] = e₁.1 ∨ xs[t] = e₂.1 := by
        simp only [R, Rect.xHi, max_def] at hhi_eq
        split_ifs at hhi_eq <;> [exact .inl hhi_eq; exact .inr hhi_eq]
      rcases this with h_e1 | h_e2
      · exact (hv_min t.val htu htv h_e1).elim
      · exact (h.hno_y₂ t.val htu ht_j h_e2).elim
    exact (h.hno_mid t.val htu ht_j
      ⟨by rw [min_comm]; exact hlo_lt, by rw [max_comm]; exact hhi_lt⟩).elim
  refine ⟨R, ⟨lt_of_le_of_lt hv_le h.hs₁_lt_j, ⟨hx_ne, Fin.lt_def.mpr hv_gt⟩, h.hy₂, hv_eq,
    hxj, hunsat, fun t ht1 ht2 ⟨h1, h2⟩ => h.hno_mid t ht1 ht2
      ⟨by rw [min_comm]; exact h1, by rw [max_comm]; exact h2⟩,
    h.hno_y₂, fun t ht1 ht2 htx => h.hskip_left t ht1 (lt_of_lt_of_le ht2 hv_le) htx,
    fun t ht1 ht2 hxt => h.hskip_right t ht1 (lt_of_lt_of_le ht2 hv_le) hxt⟩, rfl⟩

/-- If an access point `p` has `B.xLo < p.1 < B.xHi` for a `FunnelRectWitness` `B`, its time
coordinate cannot lie in `[B.bot.2, B.top.2]`. -/
private theorem funnelRectWitness_openX_not_t {xs : List α} {jB : Fin xs.length}
    {B : Rect α (Fin xs.length)} (wB : FunnelRectWitness xs jB B)
    {p : α × Fin xs.length} (hpmem : p ∈ accessPoints xs) (hpeq : xs[p.2] = p.1)
    (hx1 : B.xLo < p.1) (hx2 : p.1 < B.xHi) :
    (p.2.val < B.top.2.val → p.2.val < B.bot.2.val) ∧
      (B.bot.2.val < p.2.val → B.top.2.val < p.2.val) := by
  have hnot_mid : ∀ x : α, x = B.xLo ∨ x = B.xHi → ¬ (B.xLo < x ∧ x < B.xHi) := by
    rintro x (rfl | rfl) ⟨h1, h2⟩
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  have hbot_or : B.bot.1 = B.xLo ∨ B.bot.1 = B.xHi := by
    rcases le_total B.bot.1 B.top.1 with hB | hB
    · exact .inl (min_eq_left hB).symm
    · exact .inr (max_eq_left hB).symm
  have htop_or : B.top.1 = B.xLo ∨ B.top.1 = B.xHi := by
    rcases le_total B.bot.1 B.top.1 with hB | hB
    · exact .inr (max_eq_right hB).symm
    · exact .inl (min_eq_right hB).symm
  have hpt_not : ¬ B.InInterior p := Rect.not_inInterior_of_unsat wB.hunsat hpmem
  refine ⟨fun hlt_top => by_contra fun hle => ?_, fun hgt_bot => by_contra fun hle => ?_⟩
  · push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hp_bot : p.1 = B.bot.1 := hpeq.symm.trans
        ((congrArg (fun k : Fin xs.length => xs[k]) (Fin.ext heq.symm)).trans wB.hbot_eq)
      exact hnot_mid B.bot.1 hbot_or ⟨hp_bot ▸ hx1, hp_bot ▸ hx2⟩
    · exact hpt_not ⟨hx1, hx2, hlt, hlt_top⟩
  · push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hp_top : p.1 = B.top.1 := hpeq.symm.trans
        ((congrArg (fun k : Fin xs.length => xs[k]) (Fin.ext heq)).trans wB.htop_eq)
      exact hnot_mid B.top.1 htop_or ⟨hp_top ▸ hx1, hp_top ▸ hx2⟩
    · exact hpt_not ⟨hx1, hx2, hgt_bot, hlt⟩

/-- If an access point `q` lies strictly between `B.tLo` and `B.tHi` with `q.1 < B.xHi`, then
`q.1 < B.xLo` by the chimney and unsatisfiability invariants of `FunnelRectWitness`. -/
private theorem funnelRectWitness_xLo_lt {xs : List α} {jB : Fin xs.length}
    {B : Rect α (Fin xs.length)} (wB : FunnelRectWitness xs jB B)
    {q : α × Fin xs.length} (hqmem : q ∈ accessPoints xs) (hqeq : xs[q.2] = q.1)
    (hqhi : q.1 < B.xHi) (hqt1 : B.tLo < q.2) (hqt2 : q.2 < B.tHi) :
    q.1 < B.xLo := by
  have hle : q.1 ≤ B.xLo := by
    by_contra hgt; push Not at hgt
    exact wB.hchimney q.2.val hqt1 (lt_trans hqt2 wB.hv_lt_j) ⟨hqeq.symm ▸ hgt, hqeq.symm ▸ hqhi⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hcont : B.Contains q := ⟨heq.symm ▸ le_rfl, hqhi.le, hqt1.le, hqt2.le⟩
  rcases wB.hunsat.2.2.2 q hqmem hcont with h | h
  · exact hqt1.ne' (congrArg Prod.snd h)
  · exact hqt2.ne (congrArg Prod.snd h)

/-- Right-corner independence for `FunnelRectWitness`: neither `(A.xHi, A.tHi)` nor
`(A.xHi, A.tLo)` lies in `B.InInterior`. -/
private theorem funnelRectWitness_not_rightCorner_inInterior {xs : List α}
    {jA jB : Fin xs.length} {A B : Rect α (Fin xs.length)}
    (wA : FunnelRectWitness xs jA A) (wB : FunnelRectWitness xs jB B) :
    ¬ B.InInterior (A.xHi, A.tHi) ∧ ¬ B.InInterior (A.xHi, A.tLo) := by
  have hpt_not : ∀ p ∈ accessPoints xs, ¬ B.InInterior p :=
    fun _ hp => Rect.not_inInterior_of_unsat wB.hunsat hp
  constructor
  · -- Case A: `(A.xHi, A.tHi) ∈ B.InInterior`.
    intro ⟨hx1, hx2, ht1, ht2⟩
    dsimp only at hx1 hx2 ht1 ht2
    rcases lt_or_gt_of_ne wA.hvalid.1 with hltA | hgtA
    · have heq : (A.xHi, A.tHi) = A.top := Prod.ext (max_eq_right hltA.le) rfl
      exact hpt_not A.top wA.hunsat.2.2.1 (heq ▸ ⟨hx1, hx2, ht1, ht2⟩)
    · have hAbot : A.bot.1 = A.xHi := (max_eq_left hgtA.le).symm
      have hAtop : A.top.1 = A.xLo := (min_eq_right hgtA.le).symm
      have hu1_lt_u2 : A.bot.2.val < B.bot.2.val :=
        (funnelRectWitness_openX_not_t wB wA.hunsat.2.1 wA.hbot_eq (hAbot ▸ hx1) (hAbot ▸ hx2)).1
          (lt_trans wA.hvalid.2 ht2)
      have hAlo_lt : A.xLo < B.xLo := hAtop ▸ funnelRectWitness_xLo_lt wB wA.hunsat.2.2.1
        wA.htop_eq (lt_trans (hAbot ▸ hgtA) hx2) ht1 ht2
      by_cases hj12 : jA.val < jB.val
      · rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
        · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
          exact wA.hchimney B.bot.2.val hu1_lt_u2 (lt_trans ht1 wA.hv_lt_j)
            ⟨wB.hbot_eq.symm ▸ hBbot.symm ▸ hAlo_lt, wB.hbot_eq.symm ▸ hBbot.symm ▸ hx1⟩
        · have hBbot : B.bot.1 = B.xHi := (max_eq_left hgtB.le).symm
          have hgt_j1 : xs[jA] < xs[B.bot.2.val]'(B.bot.2.isLt) := by
            rw [show xs[B.bot.2.val]'(B.bot.2.isLt) = B.bot.1 from wB.hbot_eq, hBbot]
            exact lt_trans wA.hxj_mid.2 hx2
          obtain ⟨t', ht'1, ht'2, hxj_t', ht'_le⟩ :=
            wA.hskip_right B.bot.2.val hu1_lt_u2 ht1 hgt_j1
          have ht'_le_Bhi : xs[t']'(lt_trans ht'2 jA.isLt) ≤ B.xHi := by
            simpa only [show xs[B.bot.2.val]'(B.bot.2.isLt) = B.bot.1 from wB.hbot_eq,
              hBbot] using ht'_le
          have ht'_gt_Ahi : A.xHi < xs[t']'(lt_trans ht'2 jA.isLt) := by
            by_contra hle; push Not at hle
            rcases eq_or_lt_of_le hle with heq | hlt
            · exact wA.hno_bot_later t' (lt_trans hu1_lt_u2 ht'1) ht'2 (heq.trans hAbot.symm)
            · exact wA.hchimney t' (lt_trans hu1_lt_u2 ht'1) ht'2
                ⟨lt_trans wA.hxj_mid.1 hxj_t', hlt⟩
          rcases eq_or_lt_of_le ht'_le_Bhi with heq | hlt
          · exact wB.hno_bot_later t' ht'1 (lt_trans ht'2 hj12) (heq.trans hBbot.symm)
          · exact wB.hchimney t' ht'1 (lt_trans ht'2 hj12) ⟨lt_trans hx1 ht'_gt_Ahi, hlt⟩
      · push Not at hj12
        rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
        · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
          exact wA.hchimney B.bot.2.val hu1_lt_u2 (lt_trans ht1 wA.hv_lt_j)
            ⟨wB.hbot_eq.symm ▸ hBbot.symm ▸ hAlo_lt, wB.hbot_eq.symm ▸ hBbot.symm ▸ hx1⟩
        · have hBtop : B.top.1 = B.xLo := (min_eq_right hgtB.le).symm
          exact wA.hchimney B.top.2.val (lt_trans hu1_lt_u2 wB.hvalid.2)
            (lt_of_lt_of_le wB.hv_lt_j hj12)
            ⟨wB.htop_eq.symm ▸ hBtop.symm ▸ hAlo_lt, wB.htop_eq.symm ▸ hBtop.symm ▸ hx1⟩
  · -- Case B: `(A.xHi, A.tLo) ∈ B.InInterior`.
    intro ⟨hx1, hx2, ht1, ht2⟩
    dsimp only at hx1 hx2 ht1 ht2
    rcases lt_or_gt_of_ne wA.hvalid.1 with hltA | hgtA
    · have hAbot : A.bot.1 = A.xLo := (min_eq_left hltA.le).symm
      have hAtop : A.top.1 = A.xHi := (max_eq_right hltA.le).symm
      have hv2_lt_v1 : B.top.2.val < A.top.2.val :=
        (funnelRectWitness_openX_not_t wB wA.hunsat.2.2.1 wA.htop_eq (hAtop ▸ hx1) (hAtop ▸ hx2)).2
          (lt_trans ht1 wA.hvalid.2)
      have hAlo_lt : A.xLo < B.xLo := hAbot ▸ funnelRectWitness_xLo_lt wB wA.hunsat.2.1
        wA.hbot_eq (lt_trans (hAtop ▸ hltA) hx2) ht1 ht2
      rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
      · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
        have hlt_j2 : xs[A.bot.2.val]'(A.bot.2.isLt) < xs[jB] := by
          rw [show xs[A.bot.2.val]'(A.bot.2.isLt) = A.bot.1 from wA.hbot_eq, hAbot]
          exact lt_trans hAlo_lt wB.hxj_mid.1
        obtain ⟨t', ht'1, ht'2, hAlo_le_t', ht'_lt_j2⟩ :=
          wB.hskip_left A.bot.2.val ht1 ht2 hlt_j2
        have hAlo_le_t'' : A.xLo ≤ xs[t']'(lt_trans ht'2 jB.isLt) := by
          simpa only [show xs[A.bot.2.val]'(A.bot.2.isLt) = A.bot.1 from wA.hbot_eq,
            hAbot] using hAlo_le_t'
        have ht'_lt_Blo : xs[t']'(lt_trans ht'2 jB.isLt) < B.xLo := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · exact wB.hno_bot_later t' (lt_trans ht1 ht'1) ht'2 (heq.symm.trans hBbot.symm)
          · exact wB.hchimney t' (lt_trans ht1 ht'1) ht'2 ⟨hgt, lt_trans ht'_lt_j2 wB.hxj_mid.2⟩
        by_cases hj2_lt : jB.val ≤ A.top.2.val
        · rcases eq_or_lt_of_le hAlo_le_t'' with heq | hlt
          · exact wA.hno_bot_later t' ht'1
              (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
              (heq.symm.trans hAbot.symm)
          · exact wA.hchimney t' ht'1
              (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
              ⟨hlt, lt_trans ht'_lt_Blo hx1⟩
        · push Not at hj2_lt
          exact wB.hchimney A.top.2.val (lt_trans ht1 wA.hvalid.2) hj2_lt
            ⟨wA.htop_eq.symm ▸ hAtop.symm ▸ hx1, wA.htop_eq.symm ▸ hAtop.symm ▸ hx2⟩
      · have hBtop : B.top.1 = B.xLo := (min_eq_right hgtB.le).symm
        exact wA.hchimney B.top.2.val ht2 (lt_trans hv2_lt_v1 wA.hv_lt_j)
          ⟨wB.htop_eq.symm ▸ hBtop.symm ▸ hAlo_lt, wB.htop_eq.symm ▸ hBtop.symm ▸ hx1⟩
    · have heq : (A.xHi, A.tLo) = A.bot := Prod.ext (max_eq_left hgtA.le) rfl
      exact hpt_not A.bot wA.hunsat.2.1 (heq ▸ ⟨hx1, hx2, ht1, ht2⟩)

/-- Any two `FunnelRectWitness` rectangles are independent: no corner of `R₁` lies in the strict
open interior of `R₂`. -/
private theorem funnelRectWitness_not_corner_inInterior {xs : List α}
    {j₁ j₂ : Fin xs.length} {R₁ R₂ : Rect α (Fin xs.length)}
    (w₁ : FunnelRectWitness xs j₁ R₁) (w₂ : FunnelRectWitness xs j₂ R₂) :
    ¬ R₁.HasCornerInInterior R₂ := by
  have hdual_witness : ∀ {j : Fin xs.length} {R : Rect α (Fin xs.length)},
      FunnelRectWitness xs j R →
      FunnelRectWitness (xs.map OrderDual.toDual) (j.cast (List.length_map _).symm)
        ⟨(OrderDual.toDual R.bot.1, R.bot.2.cast (List.length_map _).symm),
         (OrderDual.toDual R.top.1, R.top.2.cast (List.length_map _).symm)⟩ := by
    intro j R w
    let j' : Fin (xs.map OrderDual.toDual).length := j.cast (List.length_map _).symm
    let R' : Rect αᵒᵈ (Fin (xs.map OrderDual.toDual).length) :=
      ⟨(OrderDual.toDual R.bot.1, R.bot.2.cast (List.length_map _).symm),
       (OrderDual.toDual R.top.1, R.top.2.cast (List.length_map _).symm)⟩
    have hxLo' : R'.xLo = OrderDual.toDual R.xHi := rfl
    have hxHi' : R'.xHi = OrderDual.toDual R.xLo := rfl
    have hunsat' : R'.UnsatisfiedIn (accessPoints (xs.map OrderDual.toDual)) := by
      refine ⟨⟨fun h => w.hvalid.1 (OrderDual.toDual.injective h), w.hvalid.2⟩,
        Finset.mem_image.mpr ⟨R.bot.2.cast _, Finset.mem_univ _,
          Prod.ext (by simpa [R'] using congrArg OrderDual.toDual w.hbot_eq) rfl⟩,
        Finset.mem_image.mpr ⟨R.top.2.cast _, Finset.mem_univ _,
          Prod.ext (by simpa [R'] using congrArg OrderDual.toDual w.htop_eq) rfl⟩,
        fun p hp hcp => ?_⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
      let t₀ : Fin xs.length := t.cast (List.length_map _)
      have hcp₀ : R.Contains (xs[t₀], t₀) := by
        have h1 : OrderDual.toDual R.xHi ≤ OrderDual.toDual xs[t₀] := by
          simpa only [hxLo', R', t₀, Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hcp.1
        have h2 : OrderDual.toDual xs[t₀] ≤ OrderDual.toDual R.xLo := by
          simpa only [hxHi', R', t₀, Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hcp.2.1
        exact ⟨OrderDual.toDual_le_toDual.mp h2, OrderDual.toDual_le_toDual.mp h1,
          hcp.2.2.1, hcp.2.2.2⟩
      rcases w.hunsat.2.2.2 (xs[t₀], t₀) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hcp₀ with
        heq | heq
      · left
        refine Prod.ext ?_ (Fin.ext (by simpa [R', t₀] using congrArg Fin.val (Prod.mk.inj heq).2))
        simpa [R', t₀] using congrArg OrderDual.toDual (Prod.mk.inj heq).1
      · right
        refine Prod.ext ?_ (Fin.ext (by simpa [R', t₀] using congrArg Fin.val (Prod.mk.inj heq).2))
        simpa [R', t₀] using congrArg OrderDual.toDual (Prod.mk.inj heq).1
    refine ⟨w.hv_lt_j, ⟨fun h => w.hvalid.1 (OrderDual.toDual.injective h), w.hvalid.2⟩,
      by simpa [R'] using congrArg OrderDual.toDual w.hbot_eq,
      by simpa [R'] using congrArg OrderDual.toDual w.htop_eq,
      ⟨?_, ?_⟩, hunsat', fun t ht1 ht2 ⟨h1, h2⟩ => ?_, fun t ht1 ht2 heq => ?_,
      fun t ht1 ht2 htx => ?_, fun t ht1 ht2 hxt => ?_⟩
    · change R'.xLo < _
      rw [hxLo']; simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
      exact OrderDual.toDual_lt_toDual.mpr w.hxj_mid.2
    · change _ < R'.xHi
      rw [hxHi']; simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
      exact OrderDual.toDual_lt_toDual.mpr w.hxj_mid.1
    · change R'.xLo < _ at h1; change _ < R'.xHi at h2
      rw [hxLo'] at h1; rw [hxHi'] at h2; simp only [List.getElem_map] at h1 h2
      exact w.hchimney t ht1 ht2
        ⟨OrderDual.toDual_lt_toDual.mp h2, OrderDual.toDual_lt_toDual.mp h1⟩
    · simp only [List.getElem_map] at heq
      exact w.hno_bot_later t ht1 ht2 (OrderDual.toDual.injective heq)
    · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] at htx
      obtain ⟨t', ht'1, ht'2, h1, h2⟩ := w.hskip_right t ht1 ht2 (OrderDual.toDual_lt_toDual.mp htx)
      refine ⟨t', ht'1, ht'2, ?_, ?_⟩
      · simp only [List.getElem_map]; exact OrderDual.toDual_le_toDual.mpr h2
      · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        exact OrderDual.toDual_lt_toDual.mpr h1
    · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] at hxt
      obtain ⟨t', ht'1, ht'2, h1, h2⟩ := w.hskip_left t ht1 ht2 (OrderDual.toDual_lt_toDual.mp hxt)
      refine ⟨t', ht'1, ht'2, ?_, ?_⟩
      · simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
        exact OrderDual.toDual_lt_toDual.mpr h2
      · simp only [List.getElem_map]; exact OrderDual.toDual_le_toDual.mpr h1
  obtain ⟨hR_hi, hR_lo⟩ := funnelRectWitness_not_rightCorner_inInterior w₁ w₂
  obtain ⟨hL_hi, hL_lo⟩ :=
    funnelRectWitness_not_rightCorner_inInterior (hdual_witness w₁) (hdual_witness w₂)
  intro hcor
  rcases hcor with h | h | h | h
  · exact hL_lo (by
      change OrderDual.toDual R₂.xHi < OrderDual.toDual R₁.xLo ∧
        OrderDual.toDual R₁.xLo < OrderDual.toDual R₂.xLo ∧ _
      exact ⟨OrderDual.toDual_lt_toDual.mpr h.2.1, OrderDual.toDual_lt_toDual.mpr h.1,
        h.2.2.1, h.2.2.2⟩)
  · exact hL_hi (by
      change OrderDual.toDual R₂.xHi < OrderDual.toDual R₁.xLo ∧
        OrderDual.toDual R₁.xLo < OrderDual.toDual R₂.xLo ∧ _
      exact ⟨OrderDual.toDual_lt_toDual.mpr h.2.1, OrderDual.toDual_lt_toDual.mpr h.1,
        h.2.2.1, h.2.2.2⟩)
  · exact hR_lo h
  · exact hR_hi h

/-- Count of adjacent flips in `bs` equals the cardinality of the `Fin`-filtered index set. -/
private theorem alternations_eq_card_filter (bs : List Bool) :
    alternations bs =
      (Finset.univ.filter fun i : Fin bs.length =>
        ∃ h : i.val + 1 < bs.length, bs[i] ≠ bs[i.val + 1]).card := by
  induction bs with
  | nil => simp [alternations]
  | cons a rest ih =>
    cases rest with
    | nil =>
      rw [alternations_singleton]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; rintro ⟨h, _⟩; simp at h
    | cons b tail =>
      rw [alternations_cons_cons, ih, Finset.card_filter, Finset.card_filter]
      change _ = ∑ i : Fin ((b :: tail).length + 1), _
      rw [Fin.sum_univ_succ]
      congr 1
      · by_cases hab : a ≠ b <;> simp [hab]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp

/-- Initial `FunnelWindow` at `k = j` with `lo = none, hi = none`. -/
private theorem funnelWindow_init (xs : List α) (j : Fin xs.length) :
    FunnelWindow xs j j.val none none :=
  ⟨le_rfl, fun _ h1 h2 => by omega, ⟨fun _ _ h1 h2 => by omega, fun _ h => by simp at h⟩,
    ⟨fun _ _ h1 h2 => by omega, fun _ h => by simp at h⟩⟩

private theorem mem_funnelScan_snd_mem (x : α) (lo hi : Option α) (l : List (α × ℕ))
    {e : α × ℕ × Bool} (he : e ∈ funnelScan x lo hi l) :
    (e.1, e.2.1) ∈ l := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan] at he
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    simp only [funnelScan] at he
    split_ifs at he
    · simp at he
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)
    · rcases List.mem_cons.mp he with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ he)

private theorem pairwise_funnelScan (x : α) (lo hi : Option α) (l : List (α × ℕ))
    (hl : l.Pairwise fun a b => b.2 < a.2) :
    (funnelScan x lo hi l).Pairwise fun a b => b.2.1 < a.2.1 := by
  induction l generalizing lo hi with
  | nil => simp [funnelScan]
  | cons hd tl ih =>
    rcases hd with ⟨y, idx⟩
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hl
    simp only [funnelScan]
    split_ifs
    · exact List.Pairwise.nil
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.1, b.2.1) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl
    · rw [List.pairwise_cons]
      exact ⟨fun b hb => hhd (b.1, b.2.1) (mem_funnelScan_snd_mem x _ _ tl hb), ih _ _ htl⟩
    · exact ih _ _ htl

omit [LinearOrder α] in
private theorem mem_take_zipIdx_reverse_lt (xs : List α) {k : ℕ} (hk : k ≤ xs.length)
    {b : α × ℕ} (hb : b ∈ ((xs.take k).zipIdx).reverse) :
    b.2 < k := by
  induction k with
  | zero => simp at hb
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk)] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_lt (ih (Nat.le_of_succ_le hk) hb)

omit [LinearOrder α] in
private theorem pairwise_take_zipIdx_reverse (xs : List α) (k : ℕ) (hk : k ≤ xs.length) :
    (((xs.take k).zipIdx).reverse).Pairwise fun a b => b.2 < a.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [take_zipIdx_reverse_succ xs (Nat.lt_of_succ_le hk), List.pairwise_cons]
    exact ⟨fun b hb => mem_take_zipIdx_reverse_lt xs (Nat.le_of_succ_le hk) hb,
      ih (Nat.le_of_succ_le hk)⟩

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) in sharp extra-touch form:
for any ordered BST `T₀` and any `TouchedExecution` serving `xs` from `T₀`,
`wilberSecond xs ≤ 12 * (e.cost - xs.length)`. -/
theorem wilberSecond_le_twelve_mul_cost_sub {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * (e.cost - xs.length) := by
  classical
  let altIdx (j : Fin xs.length) : Finset (Fin (funnelOf xs j).length) :=
    Finset.univ.filter fun i =>
      ∃ h : i.val + 1 < (funnelOf xs j).length,
        ((funnelOf xs j)[i]).2.2 ≠ ((funnelOf xs j)[i.val + 1]).2.2
  have hcard_alt : ∀ j : Fin xs.length, (altIdx j).card = funnelAlter xs j := by
    intro j
    rw [funnelAlter, alternations_eq_card_filter]
    refine Finset.card_bij (fun i _ => ⟨i.val, by simp [i.isLt]⟩) ?_ ?_ ?_
    · intro i hi
      obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h], by simpa using hne⟩
    · intro i₁ _ i₂ _ heq
      have hval := congrArg Fin.val heq
      exact Fin.ext hval
    · intro k hk
      obtain ⟨_, h, hne⟩ := Finset.mem_filter.mp hk
      simp only [List.length_map] at h
      refine ⟨⟨k.val, by simpa using k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, by simpa using hne⟩, Fin.ext rfl⟩
  let pairs : Finset (Σ j : Fin xs.length, Fin (funnelOf xs j).length) :=
    Finset.univ.sigma altIdx
  have hcard_pairs : pairs.card = wilberSecond xs := by
    rw [Finset.card_sigma, wilberSecond]
    exact Finset.sum_congr rfl fun j _ => hcard_alt j
  have hex_rect : ∀ (p : Σ j : Fin xs.length, Fin (funnelOf xs j).length) (hp : p ∈ pairs),
      ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs p.1 R ∧
      R.bot.2.val = ((funnelOf xs p.1)[p.2.val + 1]'(
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1)).2.1 := by
    intro p hp
    obtain ⟨_, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_, hlt, hne⟩ := Finset.mem_filter.mp hi
    have hspec := funnelScan_adj_altPairSpec xs p.1 p.1.val none none (funnelWindow_init xs p.1)
      p.2.val hlt hne
    obtain ⟨R, hwR, hbot⟩ := exists_funnelRectWitness hspec
    exact ⟨R, hwR, by rw [hbot]; rfl⟩
  choose rectF hwF hbotF using hex_rect
  let I : Finset (Rect α (Fin xs.length)) := pairs.attach.image fun p => rectF p.val p.property
  have hinj : Function.Injective (fun p : { p // p ∈ pairs } => rectF p.val p.property) := by
    rintro ⟨⟨j₁, i₁⟩, hp₁⟩ ⟨⟨j₂, i₂⟩, hp₂⟩ heq
    dsimp only at heq
    have hw₁ := hwF ⟨j₁, i₁⟩ hp₁
    have hw₂ : FunnelRectWitness xs j₂ (rectF ⟨j₁, i₁⟩ hp₁) := heq ▸ hwF ⟨j₂, i₂⟩ hp₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      · exact (hw₂.hchimney j₁.val (lt_trans hw₁.hvalid.2 hw₁.hv_lt_j) hlt hw₁.hxj_mid).elim
      · exact Fin.ext heqj
      · exact (hw₁.hchimney j₂.val (lt_trans hw₂.hvalid.2 hw₂.hv_lt_j) hgt hw₂.hxj_mid).elim
    subst hj_eq
    have hpw : (funnelOf xs j₁).Pairwise fun a b => b.2.1 < a.2.1 :=
      pairwise_funnelScan xs[j₁] none none _
        (pairwise_take_zipIdx_reverse xs j₁.val (Nat.le_of_lt j₁.isLt))
    have hbot1 := hbotF ⟨j₁, i₁⟩ hp₁
    have hbot2 := hbotF ⟨j₁, i₂⟩ hp₂
    have heq_idx :
        ((funnelOf xs j₁)[i₁.val + 1]'(
          Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1).2.1 =
        ((funnelOf xs j₁)[i₂.val + 1]'(
          Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1).2.1 := by
      rw [← hbot1, ← hbot2, heq]
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁.val i₂.val with hlt | heqi | hgt
      · have hlt' := (List.pairwise_iff_getElem.mp hpw) (i₁.val + 1) (i₂.val + 1)
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1 (by omega)
        exact (hlt'.ne heq_idx.symm).elim
      · exact Fin.ext heqi
      · have hlt' := (List.pairwise_iff_getElem.mp hpw) (i₂.val + 1) (i₁.val + 1)
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1 (by omega)
        exact (hlt'.ne heq_idx).elim
    subst hi_eq
    rfl
  have hI_card : I.card = wilberSecond xs := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard_pairs]
  have hI_indep : IndependentRects (accessPoints xs) I := by
    refine ⟨fun R hR => ?_, fun R₁ hR₁ R₂ hR₂ _ => ?_⟩
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hR
      exact (hwF p hp).hunsat
    · obtain ⟨⟨p₁, hp₁⟩, _, rfl⟩ := Finset.mem_image.mp hR₁
      obtain ⟨⟨p₂, hp₂⟩, _, rfl⟩ := Finset.mem_image.mp hR₂
      exact funnelRectWitness_not_corner_inInterior (hwF p₁ hp₁) (hwF p₂ hp₂)
  have hbound := card_independentRects_le (accessPoints_subset_executionPoints e)
    (arborallySatisfied_executionPoints hT₀ e) hI_indep
  rw [hI_card, Finset.card_sdiff, Finset.inter_eq_left.mpr (accessPoints_subset_executionPoints e),
    card_executionPoints, card_accessPoints] at hbound
  exact hbound

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for any `TouchedExecution`:
`wilberSecond xs ≤ 12 * e.cost`. -/
theorem wilberSecond_le_twelve_mul_cost {T₀ : BinaryTree α} (hT₀ : Ordered T₀) {xs : List α}
    (e : TouchedExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.cost :=
  (wilberSecond_le_twelve_mul_cost_sub hT₀ e).trans (Nat.mul_le_mul_left 12 (Nat.sub_le _ _))

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the touched-node cost of any
pointer-and-rotation `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_touchedCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.touchedCost := by
  simpa only [BSTExecution.cost_toTouchedExecution] using
    wilberSecond_le_twelve_mul_cost hT₀ (e.toTouchedExecution hT₀)

/-- **Wilber's Second Lower Bound (Funnel Bound)** ([Wilber1989]) for the atomic
pointer-and-rotation step cost of any `BSTExecution`. -/
theorem wilberSecond_le_twelve_mul_stepCost {T₀ : BinaryTree α} (hT₀ : Ordered T₀)
    {xs : List α} (e : BSTExecution T₀ xs) :
    wilberSecond xs ≤ 12 * e.stepCost :=
  (wilberSecond_le_twelve_mul_touchedCost hT₀ e).trans
    (Nat.mul_le_mul_left 12 e.touchedCost_le_stepCost)

end WilberSecond

end Cslib.DataStructure.SplayTree
