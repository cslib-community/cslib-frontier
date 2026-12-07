/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberFirst
import CslibFrontier.Tactic.FinsetCard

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
    have hbox : ∀ t' : Fin xs.length, t₁ ≤ t' → t' ≤ t₂ → inBox (x₁, t₁) (x₂, t₂) (w, t') :=
      fun t' h1 h2 => ⟨haw, hwb, min_le_of_left_le h1, le_max_of_le_right h2⟩
    by_cases hwx : w = x₁
    · subst hwx
      by_cases hmid : ∃ j : Fin xs.length, t₁.val + 1 ≤ j.val ∧ j.val < t₂.val ∧
          w ∈ e.touchedAt j
      · obtain ⟨j, hj1, hj2, hwj⟩ := hmid
        refine ⟨(w, j), (mem_executionPoints e w j).mpr hwj,
          hbox j (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)),
          fun h => by have := congrArg Fin.val (Prod.mk.inj h).2; omega,
          fun h => by have := congrArg Fin.val (Prod.mk.inj h).2; omega⟩
      · push Not at hmid
        have hsub_eq := subtreeAt_treeAt_eq_of_not_touched e hx₁_t
          (Nat.succ_le_of_lt htlt) (Nat.le_of_lt t₂.isLt) hmid
        have hanc_t2 : Ancestor (e.treeAt t₂.castSucc) w x₂ := by
          have h1 : Ancestor (e.treeAt t₁.succ) w x₂ := hw_anc x₂ hx₂_A
          rw [Ancestor] at h1 ⊢
          exact hsub_eq.symm ▸ h1
        have hw_t2 : w ∈ e.touchedAt t₂ := (e.step_spec t₂).1.upper_before w x₂ hanc_t2 hx₂_touch
        exact ⟨(w, t₂), (mem_executionPoints e w t₂).mpr hw_t2, hbox t₂ htlt.le le_rfl,
          fun h => htlt.ne' (Prod.mk.inj h).2, fun h => hxne (Prod.mk.inj h).1⟩
    · have hw_t1 : w ∈ e.touchedAt t₁ :=
        (e.step_spec t₁).1.upper_after w x₁ (hw_anc x₁ hx₁_A) hx₁_touch
      exact ⟨(w, t₁), (mem_executionPoints e w t₁).mpr hw_t1, hbox t₁ le_rfl htlt.le,
        fun h => hwx (Prod.mk.inj h).1, fun h => htlt.ne (Prod.mk.inj h).2⟩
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
  simp only [Rect.HasCornerInInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi, exists_and_left,
    or_and_right, exists_or, exists_eq_left]
  rcases le_total R₁.bot.1 R₁.top.1 with h | h
  · simp only [min_eq_left h, max_eq_right h]
    tauto
  · simp only [min_eq_right h, max_eq_left h]
    tauto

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
        let Ga := G.filter fun e => e.1 = a₀
        have hGa_ne : Ga.Nonempty :=
          let ⟨e, heG, hea⟩ := Finset.mem_image.mp (Finset.min'_mem _ hA_img)
          ⟨e, Finset.mem_filter.mpr ⟨heG, hea⟩⟩
        let b₀ := (Ga.image Prod.snd).max' (hGa_ne.image _)
        have he₀G : (a₀, b₀) ∈ G := by
          obtain ⟨⟨a, b⟩, heGa, rfl⟩ :=
            Finset.mem_image.mp (Finset.max'_mem (Ga.image Prod.snd) (hGa_ne.image _))
          obtain ⟨heG, rfl⟩ := Finset.mem_filter.mp heGa; exact heG
        obtain ⟨ha₀A, hb₀B⟩ := Finset.mem_product.mp (hsub he₀G)
        have hstep : ∀ (A' : Finset ι₁) (B' : Finset ι₂), A'.card + B'.card = n →
            G.erase (a₀, b₀) ⊆ A' ×ˢ B' → G.card ≤ A.card + B.card := fun A' B' hsum' hsub' => by
          have hih := ih hsum' hsub' fun e₁ he₁ e₂ he₂ =>
            hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)
          have hcard : G.card = (G.erase (a₀, b₀)).card + 1 := (Finset.card_erase_add_one he₀G).symm
          omega
        by_cases huniq : ∀ e ∈ Ga, e = (a₀, b₀)
        · refine hstep (A.erase a₀) B (by
            rw [Finset.card_erase_of_mem ha₀A]; have := Finset.card_pos.mpr ⟨a₀, ha₀A⟩; omega) ?_
          intro e he
          obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
          obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
          exact Finset.mem_product.mpr
            ⟨Finset.mem_erase.mpr
              ⟨fun hea => hne (huniq e (Finset.mem_filter.mpr ⟨heG, hea⟩)), he1⟩, he2⟩
        · push Not at huniq
          obtain ⟨e₁, he₁Ga, he₁_ne⟩ := huniq
          obtain ⟨he₁G, he₁a⟩ := Finset.mem_filter.mp he₁Ga
          have hb₁_lt : e₁.2 < b₀ := lt_of_le_of_ne
            (Finset.le_max' (Ga.image Prod.snd) e₁.2 (Finset.mem_image.mpr ⟨e₁, he₁Ga, rfl⟩))
            fun hbe => he₁_ne (Prod.ext he₁a hbe)
          refine hstep A (B.erase b₀) (by
            rw [Finset.card_erase_of_mem hb₀B]; have := Finset.card_pos.mpr ⟨b₀, hb₀B⟩; omega) ?_
          intro e he
          obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
          obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
          refine Finset.mem_product.mpr ⟨he1, Finset.mem_erase.mpr ⟨fun heb => ?_, he2⟩⟩
          have ha_lt : a₀ < e.1 := lt_of_le_of_ne
            (Finset.min'_le (G.image Prod.fst) e.1 (Finset.mem_image.mpr ⟨e, heG, rfl⟩))
            fun hea => hne (Prod.ext hea.symm heb)
          exact hnc e₁ he₁G e heG ⟨he₁a.symm ▸ ha_lt, heb ▸ hb₁_lt⟩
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

/-- Horizontal order-duality (`αᵒᵈ`) preserves closed box membership on the same points. -/
private theorem Rect.contains_dualX (R : Rect α β) (p : α × β) :
    Rect.Contains (α := αᵒᵈ) R p ↔ R.Contains p :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩⟩

/-- Horizontal order-duality (`αᵒᵈ`) preserves open interior membership. -/
private theorem Rect.inInterior_dualX (R : Rect α β) (p : α × β) :
    Rect.InInterior (α := αᵒᵈ) R p ↔ R.InInterior p :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h2, h1, h3, h4⟩⟩

/-- Horizontal order-duality (`αᵒᵈ`) preserves `IndependentRects`. -/
private theorem IndependentRects.dualX {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) : IndependentRects (α := αᵒᵈ) X I :=
  ⟨fun R hR => let ⟨hv, hb, ht, hu⟩ := hI.1 R hR
    ⟨hv, hb, ht, fun u huX hc => hu u huX ((Rect.contains_dualX (α := α) R u).mp hc)⟩,
   fun R₁ h1 R₂ h2 hne h => hI.2 R₁ h1 R₂ h2 hne (by
     rcases h with h | h | h | h
     exacts [.inr (.inr (.inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h))),
       .inr (.inr (.inr ((Rect.inInterior_dualX (α := α) R₂ _).mp h))),
       .inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h),
       .inr (.inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h))])⟩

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

omit [LinearOrder α] [LinearOrder β] in
private theorem filter_eq_of_iff {ι : Type*} {s : Finset ι} {p q : ι → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter _ p dp s = @Finset.filter _ q dq s :=
  Finset.ext fun x => by
    simp only [@Finset.mem_filter _ _ dp, @Finset.mem_filter _ _ dq]
    exact and_congr_right fun _ => h x

/-- 180° order-dual rotation (`αᵒᵈ × βᵒᵈ` swapping `bot`/`top`), preserving up-right orientation. -/
private def Rect.rot (R : Rect α β) : Rect αᵒᵈ βᵒᵈ := ⟨R.top, R.bot⟩

private theorem Rect.contains_rot (R : Rect α β) (p : α × β) :
    R.rot.Contains (p : αᵒᵈ × βᵒᵈ) ↔ R.Contains p :=
  ⟨fun ⟨h1, h2, h3, h4⟩ =>
    ⟨le_of_eq_of_le (min_comm R.bot.1 R.top.1) h2, le_of_le_of_eq h1 (max_comm R.top.1 R.bot.1),
      h4, h3⟩,
   fun ⟨h1, h2, h3, h4⟩ =>
    ⟨le_of_le_of_eq (α := α) h2 (max_comm R.bot.1 R.top.1),
      le_of_eq_of_le (α := α) (min_comm R.top.1 R.bot.1) h1, h4, h3⟩⟩

private theorem Rect.inInterior_rot (R : Rect α β) (p : α × β) :
    R.rot.InInterior (p : αᵒᵈ × βᵒᵈ) ↔ R.InInterior p :=
  ⟨fun ⟨h1, h2, h3, h4⟩ =>
    ⟨lt_of_eq_of_lt (min_comm R.bot.1 R.top.1) h2, lt_of_lt_of_eq h1 (max_comm R.top.1 R.bot.1),
      h4, h3⟩,
   fun ⟨h1, h2, h3, h4⟩ =>
    ⟨lt_of_lt_of_eq (α := α) h2 (max_comm R.bot.1 R.top.1),
      lt_of_eq_of_lt (α := α) (min_comm R.top.1 R.bot.1) h1, h4, h3⟩⟩

open scoped Classical in
/-- 180° order-duality (`αᵒᵈ × βᵒᵈ` with `Rect.rot`) preserves `IndependentRects`. -/
private theorem IndependentRects.rot {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) :
    IndependentRects (α := αᵒᵈ) (β := βᵒᵈ) X (I.image Rect.rot) := by
  refine ⟨fun R' hR' => ?_, fun R₁' h1' R₂' h2' hne h => ?_⟩
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hR'
    obtain ⟨⟨hv1, hv2⟩, hb, ht, hu⟩ := hI.1 R hR
    exact ⟨⟨hv1.symm, hv2⟩, ht, hb, fun u huX hc =>
      (hu u huX ((Rect.contains_rot R u).mp hc)).symm⟩
  · obtain ⟨R₁, h1, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨R₂, h2, rfl⟩ := Finset.mem_image.mp h2'
    refine hI.2 R₁ h1 R₂ h2 (fun he => hne (congrArg Rect.rot he)) ?_
    obtain ⟨p, q, hp, hq, hint⟩ := Rect.hasCornerInInterior_iff.mp h
    exact Rect.hasCornerInInterior_iff.mpr
      ⟨p, q, hp.symm, hq.symm, (Rect.inInterior_rot R₂ (p.1, q.2)).mp hint⟩

open scoped Classical in
private theorem upRight_mem {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1) :
    R ∈ I ∧ R.Contains r ∧ R.bot.1 < R.top.1 ∧
      R.bot.1 ≤ r.1 ∧ r.1 ≤ R.top.1 ∧ R.bot.2 ≤ r.2 ∧ r.2 ≤ R.top.2 :=
  let ⟨hRI, hc, hu⟩ := Finset.mem_filter.mp hR
  ⟨hRI, hc, hu, (Rect.contains_iff_of_upRight hu r).mp hc⟩

open scoped Classical in
/-- Bottom and top point-corners of up-right rectangles in `I` containing `r ∉ X` each form an
antichain. -/
private theorem upRight_antichain {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) {R₁ R₂ : Rect α β}
    (h1 : R₁ ∈ I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1)
    (h2 : R₂ ∈ I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1) :
    ((R₁.bot.1 = R₂.bot.1 → R₁.bot = R₂.bot) ∧ (R₁.bot.2 = R₂.bot.2 → R₁.bot = R₂.bot) ∧
      (R₁.bot.1 < R₂.bot.1 → R₂.bot.2 < R₁.bot.2)) ∧
    ((R₁.top.1 = R₂.top.1 → R₁.top = R₂.top) ∧ (R₁.top.2 = R₂.top.2 → R₁.top = R₂.top) ∧
      (R₁.top.1 < R₂.top.1 → R₂.top.2 < R₁.top.2)) :=
  ⟨antichain_facts (c := Rect.bot) (fun A hA B hB hx ht => by
    obtain ⟨hAI, hAr, hAu, hA'⟩ := upRight_mem hA
    obtain ⟨hBI, -, -, hB'⟩ := upRight_mem hB
    exact ((upRight_eq_of_contains hI hr hAI hAr hAu (hI.1 B hBI).2.1
      ((Rect.contains_iff_of_upRight hAu _).mpr ⟨hx, hB'.1.trans hA'.2.1, ht,
        hB'.2.2.1.trans hA'.2.2.2⟩)).1 hB'.1 hB'.2.2.1).symm) h1 h2,
   antichain_facts (c := Rect.top) (fun A hA B hB hx ht => by
    obtain ⟨hAI, -, -, hA'⟩ := upRight_mem hA
    obtain ⟨hBI, hBr, hBu, hB'⟩ := upRight_mem hB
    exact (upRight_eq_of_contains hI hr hBI hBr hBu (hI.1 A hAI).2.2.1
      ((Rect.contains_iff_of_upRight hBu _).mpr ⟨hB'.1.trans hA'.2.1, hx,
        hB'.2.2.1.trans hA'.2.2.2, ht⟩)).2 hA'.2.1 hA'.2.2.2) h1 h2⟩

open scoped Classical in
/-- The northwest corner `(R₂.bot.1, R₂.top.2)` of `R₂ ∈ S` cannot lie strictly inside `R₁ ∈ S`. -/
private theorem upRight_nw_not_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} {R₁ R₂ : Rect α β}
    (h1 : R₁ ∈ I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1)
    (h2 : R₂ ∈ I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1)
    (hx1 : R₁.bot.1 < R₂.bot.1) (hx2 : R₂.bot.1 < R₁.top.1)
    (ht1 : R₁.bot.2 < R₂.top.2) (ht2 : R₂.top.2 < R₁.top.2) : False := by
  obtain ⟨h1I, -, h1u, -⟩ := upRight_mem h1
  obtain ⟨h2I, -⟩ := upRight_mem h2
  refine hI.2 R₂ h2I R₁ h1I (fun he => lt_irrefl _ (he ▸ hx1))
    (Rect.hasCornerInInterior_iff.2 ⟨R₂.bot, R₂.top, .inl rfl, .inr rfl, ?_⟩)
  simp only [Rect.InInterior, Rect.xLo, Rect.xHi, Rect.tLo, Rect.tHi, min_eq_left h1u.le,
    max_eq_right h1u.le]
  exact ⟨hx1, hx2, ht1, ht2⟩

open scoped Classical in
/-- Half-bound for `card_upRight_hit_le`: among up-right rectangles in `I` containing `r ∉ X`,
those with `bot ∈ PL` (counting `H₀` by bottom `x`-coordinates) plus those with `bot ∉ PL`,
`top ∉ PR`, `bot.1 = r.1` number at most `PL.card + 3`. Applying this directly and under
`Rect.rot` yields both halves of `card_upRight_hit_le`. -/
private theorem card_upRight_half_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {S : Finset (Rect α β)} (hS : S = I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1)
    {PL PR : Finset (α × β)}
    (hPL' : PL = (S.image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2)
    (hPR' : PR = (S.image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2) :
    (S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2).card +
      ((S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR).image fun R => R.bot.1).card +
      (S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1).card +
      (S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR ∧ R.bot.1 = r.1).card ≤ PL.card + 3 := by
  let H₀ := S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR
  let HL := S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1
  let HB := S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2
  let Hbb₁ := S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR ∧ R.bot.1 = r.1
  have hS' {R} (h : R ∈ S) := hS ▸ h
  have hPL {p} (h : p ∈ PL) := (Finset.mem_filter.mp (Eq.mp (congrArg (p ∈ ·) hPL') h)).2
  have hPR {q} (h : q ∈ PR) := (Finset.mem_filter.mp (Eq.mp (congrArg (q ∈ ·) hPR') h)).2
  have hHL : HL.card ≤ (HL.image fun R => R.bot.1).card :=
    (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
      obtain ⟨h1S, -, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, -, e2⟩ := Finset.mem_filter.mp h2
      have ⟨hB, hT⟩ := upRight_antichain hI hr (hS' h1S) (hS' h2S)
      exact Rect.ext (hB.1 e) (hT.1 (e1.trans e2.symm))).ge
  have hHB : HB.card ≤ (HB.image fun R => R.bot.1).card :=
    (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
      obtain ⟨h1S, -, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, -, e2⟩ := Finset.mem_filter.mp h2
      have ⟨hB, hT⟩ := upRight_antichain hI hr (hS' h1S) (hS' h2S)
      exact Rect.ext (hB.1 e) (hT.2.1 (e1.trans e2.symm))).ge
  have hsub {H : Finset (Rect α β)} (hH : ∀ R ∈ H, R.bot ∈ PL) :=
    Finset.image_subset_iff.mpr fun R hR => Finset.mem_image_of_mem Prod.fst (hH R hR)
  have hle {H₁ H₂ : Finset (Rect α β)} (h : ∀ R₁ ∈ H₁, ∀ R₂ ∈ H₂, R₂.bot.1 < R₁.bot.1 → False) :
      ∀ a ∈ H₁.image fun R => R.bot.1, ∀ b ∈ H₂.image fun R => R.bot.1, a ≤ b := fun _ ha _ hb => by
    obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨R₂, hR₂, rfl⟩ := Finset.mem_image.mp hb
    exact not_lt.mp (h R₁ hR₁ R₂ hR₂)
  have hPL_bound : (HB.image fun R => R.bot.1).card + (H₀.image fun R => R.bot.1).card +
      (HL.image fun R => R.bot.1).card ≤ PL.card + 2 := by
    refine (card_three_ordered_subsets_le (hsub fun _ h => (Finset.mem_filter.mp h).2.1)
      (hsub fun _ h => (Finset.mem_filter.mp h).2.1) (hsub fun _ h => (Finset.mem_filter.mp h).2.1)
      (hle fun R₁ h1 R₂ h2 hlt => ?_) (hle fun R₁ h1 R₂ h2 hlt => ?_)
      (hle fun R₁ h1 R₂ h2 hlt => ?_)).trans (Nat.add_le_add_right Finset.card_image_le 2)
    · obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
      exact upRight_nw_not_inInterior hI (hS' h2S) (hS' h1S) hlt ((hPL h1L).1.trans (hPR h2R).1)
        (e1 ▸ (hPL h2L).2) (e1 ▸ (hPR h2R).2)
    · obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
      exact upRight_nw_not_inInterior hI (hS' h2S) (hS' h1S) hlt (e2 ▸ (hPL h1L).1)
        ((hPL h2L).2.trans (hPR h1R).2)
        ((upRight_antichain hI hr (hS' h2S) (hS' h1S)).2.2.2 (e2 ▸ (hPR h1R).1))
    · obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
      have ht2 : r.2 < R₂.top.2 := (upRight_mem (hS' h2S)).2.2.2.2.2.2.lt_of_ne fun h =>
        hr (Prod.ext e2.symm h ▸ (hI.1 R₂ (upRight_mem (hS' h2S)).1).2.2.1)
      exact upRight_nw_not_inInterior hI (hS' h2S) (hS' h1S) hlt (e2 ▸ (hPL h1L).1)
        (e1 ▸ (hPL h2L).2) (e1 ▸ ht2)
  have hHbb₁ : Hbb₁.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 => by
    obtain ⟨h1S, -, h1R, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, -, h2R, e2⟩ := Finset.mem_filter.mp h2
    have htop := fun {R} (hRS : R ∈ S) (hR : R.top ∉ PR) (eb : R.bot.1 = r.1) =>
      (upRight_mem (hS' hRS)).2.2.2.2.2.2.eq_or_lt.resolve_right fun hlt =>
        hR (hPR'.symm ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hRS, eb ▸ (upRight_mem (hS' hRS)).2.2.1, hlt⟩)
    let ⟨hB, hT⟩ := upRight_antichain hI hr (hS' h1S) (hS' h2S)
    exact Rect.ext (hB.1 (e1.trans e2.symm))
      (hT.2.1 ((htop h1S h1R e1).symm.trans (htop h2S h2R e2)))
  change HB.card + (H₀.image fun R => R.bot.1).card + HL.card + Hbb₁.card ≤ PL.card + 3
  omega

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
  let H₀ := S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR
  let HL := S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1
  let HB := S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2
  let HR := S.filter fun R => R.top ∈ PR ∧ R.bot.1 = r.1
  let HT := S.filter fun R => R.top ∈ PR ∧ R.bot.2 = r.2
  let Hbb₁ := S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR ∧ R.bot.1 = r.1
  let Hbb₂ := S.filter fun R => R.top ∉ PR ∧ R.bot ∉ PL ∧ R.top.1 = r.1
  let A₀ := H₀.image fun R => R.bot.1
  let B₀ := H₀.image fun R => R.top.1
  have hcover : S ⊆ (H₀ ∪ HL ∪ HB ∪ Hbb₁) ∪ (HR ∪ HT ∪ Hbb₂) := by
    intro R hR
    obtain ⟨hRI, -, -, hb1, ht1, hb2, ht2⟩ := upRight_mem hR
    have hPL : R.bot ∈ PL ↔ R.bot.1 < r.1 ∧ R.bot.2 < r.2 := by
      simp only [PL, Finset.mem_filter, Finset.mem_image_of_mem Rect.bot hR, true_and]
    have hPR : R.top ∈ PR ↔ r.1 < R.top.1 ∧ r.2 < R.top.2 := by
      simp only [PR, Finset.mem_filter, Finset.mem_image_of_mem Rect.top hR, true_and]
    simp only [H₀, HL, HB, HR, HT, Hbb₁, Hbb₂, Finset.mem_union, Finset.mem_filter, hR, true_and,
      hPL, hPR]
    rcases hb1.lt_or_eq with hb1 | hb1
    · rcases ht1.lt_or_eq with ht1 | ht1
      · rcases hb2.lt_or_eq with hb2 | hb2
        · rcases ht2.lt_or_eq with ht2 | ht2
          · exact Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨⟨hb1, hb2⟩, ht1, ht2⟩
          · exact Or.inl <| Or.inl <| Or.inr ⟨⟨hb1, hb2⟩, ht2.symm⟩
        · exact Or.inr <| Or.inl <| Or.inr ⟨⟨ht1, hb2 ▸ (hI.1 R hRI).1.2⟩, hb2⟩
      · by_cases hb2' : R.bot.2 < r.2
        · exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨hb1, hb2'⟩, ht1.symm⟩
        · exact Or.inr <| Or.inr ⟨fun h => lt_irrefl _ (ht1 ▸ h.1), fun h => hb2' h.2, ht1.symm⟩
    · by_cases hR' : r.1 < R.top.1 ∧ r.2 < R.top.2
      · exact Or.inr <| Or.inl <| Or.inl ⟨hR', hb1⟩
      · exact Or.inl <| Or.inr ⟨fun h => lt_irrefl _ (hb1 ▸ h.1), hR', hb1⟩
  have hH₀ : H₀.card ≤ A₀.card + B₀.card := by
    have hinj : Set.InjOn (fun R : Rect α β => (R.bot.1, R.top.1)) H₀ := fun R₁ h1 R₂ h2 e =>
      let ⟨hB, hT⟩ := upRight_antichain hI hr (Finset.mem_filter.mp h1).1
        (Finset.mem_filter.mp h2).1
      Rect.ext (hB.1 (Prod.mk.inj e).1) (hT.1 (Prod.mk.inj e).2)
    rw [← Finset.card_image_of_injOn hinj]
    refine card_nonCrossing_le (fun e he => ?_) fun e₁ he₁ e₂ he₂ ⟨hx1, hx2⟩ => ?_
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hR, Finset.mem_image_of_mem _ hR⟩
    obtain ⟨R₁, h1, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨R₂, h2, rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨h1S, -, h1R⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
    exact upRight_nw_not_inInterior hI h1S h2S hx1
      ((Finset.mem_filter.mp h2L).2.1.trans (Finset.mem_filter.mp h1R).2.1)
      ((upRight_mem h1S).2.2.2.2.2.1.trans_lt (Finset.mem_filter.mp h2R).2.2)
      ((upRight_antichain hI hr h1S h2S).2.2.2 hx2)
  have hhalf₁ : HB.card + A₀.card + HL.card + Hbb₁.card ≤ PL.card + 3 :=
    card_upRight_half_le hI hr rfl rfl rfl
  have hhalf₂ : HT.card + B₀.card + HR.card + Hbb₂.card ≤ PR.card + 3 := by
    let r' : αᵒᵈ × βᵒᵈ := r
    let PL' : Finset (αᵒᵈ × βᵒᵈ) := PL
    let PR' : Finset (αᵒᵈ × βᵒᵈ) := PR
    have hS' : S.image Rect.rot = (I.image Rect.rot).filter fun R : Rect αᵒᵈ βᵒᵈ =>
        R.Contains r' ∧ R.bot.1 < R.top.1 := by
      rw [Finset.filter_image]
      exact congrArg (Finset.image Rect.rot)
        (Finset.filter_congr fun R _ => and_congr (Rect.contains_rot R r).symm Iff.rfl)
    have himg {f : Rect αᵒᵈ βᵒᵈ → αᵒᵈ × βᵒᵈ} {P : αᵒᵈ × βᵒᵈ → Prop} {dP : DecidablePred P}
        {Q : α × β → Prop} {dQ : DecidablePred Q} (hPQ : ∀ p, Q p ↔ P p) :
        @Finset.filter _ Q dQ (S.image (f ∘ Rect.rot)) =
          @Finset.filter _ P dP ((S.image Rect.rot).image f) := by
      rw [Finset.image_image]
      exact filter_eq_of_iff hPQ
    have hPL' : PR' = ((S.image Rect.rot).image Rect.bot).filter fun p : αᵒᵈ × βᵒᵈ =>
        p.1 < r'.1 ∧ p.2 < r'.2 := himg (f := Rect.bot) fun _ => Iff.rfl
    have hPR' : PL' = ((S.image Rect.rot).image Rect.top).filter fun q : αᵒᵈ × βᵒᵈ =>
        r'.1 < q.1 ∧ r'.2 < q.2 := himg (f := Rect.top) fun _ => Iff.rfl
    have hrot := card_upRight_half_le (α := αᵒᵈ) (β := βᵒᵈ) hI.rot (r := r') hr hS' hPL' hPR'
    have hfilt {P : Rect αᵒᵈ βᵒᵈ → Prop} {dP : DecidablePred P} :
        (@Finset.filter _ P dP (S.image Rect.rot)).card = (S.filter fun R => P R.rot).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _
        (Function.LeftInverse.injective (g := fun R : Rect αᵒᵈ βᵒᵈ => ⟨R.top, R.bot⟩)
          fun ⟨_, _⟩ => rfl)]
    have hB₀' : (((S.image Rect.rot).filter fun R : Rect αᵒᵈ βᵒᵈ =>
        R.bot ∈ PR' ∧ R.top ∈ PL').image fun R => R.bot.1).card = B₀.card := by
      rw [Finset.filter_image, Finset.image_image]
      exact congrArg (fun T => (T.image fun R : Rect α β => R.top.1).card)
        (filter_eq_of_iff fun _ => and_comm)
    rwa [hfilt, hB₀', hfilt, hfilt] at hrot
  have hSc : S.card ≤ H₀.card + HL.card + HB.card + Hbb₁.card +
      (HR.card + HT.card + Hbb₂.card) :=
    (Finset.card_le_card hcover).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add
        ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right (Finset.card_union_le _ _) _) _)
        ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right (Finset.card_union_le _ _) _)
  omega

open scoped Classical in
/-- Mirror bound on up-left (`top.1 < bot.1`) rectangles containing `r ∉ X`, deduced by
horizontal order-duality (`αᵒᵈ`) from `card_upRight_hit_le`. -/
private theorem card_upLeft_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    let S := I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1
    let QR := (S.image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2
    let QL := (S.image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2
    S.card ≤ QR.card + QL.card + 6 := by
  intro S QR QL
  let I' : Finset (Rect αᵒᵈ β) := I
  let r' : αᵒᵈ × β := r
  let S' : Finset (Rect αᵒᵈ β) := S
  let QR' : Finset (αᵒᵈ × β) := QR
  let QL' : Finset (αᵒᵈ × β) := QL
  have hdual := card_upRight_hit_le (α := αᵒᵈ) (I := I') (r := r') hI.dualX hr
  dsimp only at hdual
  have hS : (I'.filter fun R => R.Contains r' ∧ R.bot.1 < R.top.1) = S' :=
    filter_eq_of_iff fun R => and_congr (Rect.contains_dualX (α := α) R r) Iff.rfl
  rw [hS] at hdual
  have hQR : ((S'.image Rect.bot).filter fun p => p.1 < r'.1 ∧ p.2 < r'.2) = QR' :=
    filter_eq_of_iff fun _ => Iff.rfl
  have hQL : ((S'.image Rect.top).filter fun q => r'.1 < q.1 ∧ r'.2 < q.2) = QL' :=
    filter_eq_of_iff fun _ => Iff.rfl
  rwa [hQR, hQL] at hdual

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
  have hside_xHi : ¬ R₁.InInterior (R₀.xHi, r.2) := fun hin =>
    not_xLo_split_inInterior (α := αᵒᵈ) hI.dualX h0 h1 ((R₀.contains_dualX r).mpr hr0)
      (fun hc => hr1 ((R₁.contains_dualX r).mp hc)) ((R₁.inInterior_dualX _).mpr hin)
  have hside_t : ∀ {t₀ : β} {c : α × β}, c ∈ X → R₁.xLo ≤ c.1 → c.1 ≤ R₁.xHi →
      R₁.InInterior (r.1, t₀) → R₀.tLo < c.2 → c.2 < R₀.tHi →
      (¬ R₁.InInterior (R₀.xLo, t₀) ∧ ¬ R₁.InInterior (R₀.xHi, t₀)) →
      (¬ R₀.InInterior (R₁.xLo, c.2) ∧ ¬ R₀.InInterior (R₁.xHi, c.2)) → False := by
    intro t₀ c hcX hcx1 hcx2 ⟨hx1, hx2, ht1, ht2⟩ hct1 hct2 ⟨hL1, hR1⟩ ⟨hL0, hR0⟩
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm
      (le_of_not_gt fun h => hL1 ⟨h, lt_of_le_of_lt hr0.1 hx2, ht1, ht2⟩)
      (le_of_not_gt fun h => hL0 ⟨h, lt_of_lt_of_le hx1 hr0.2.1, hct1, hct2⟩)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm
      (le_of_not_gt fun h => hR0 ⟨lt_of_le_of_lt hr0.1 hx2, h, hct1, hct2⟩)
      (le_of_not_gt fun h => hR1 ⟨lt_of_lt_of_le hx1 hr0.2.1, h, ht1, ht2⟩)
    rcases h0_unsat.2.2.2 c hcX ⟨hxl_eq ▸ hcx1, hxh_eq ▸ hcx2, hct1.le, hct2.le⟩ with rfl | rfl
    exacts [hct1.ne rfl, hct2.ne rfl]
  have hside_tLo : ¬ R₁.InInterior (r.1, R₀.tLo) := fun hin =>
    hside_t h1_unsat.2.2.1 (min_le_right _ _) (le_max_right _ _) hin hin.2.2.2
      (lt_of_lt_of_le (lt_of_not_ge fun hle =>
        hr1 ⟨hin.1.le, hin.2.1.le, hin.2.2.1.le.trans hr0.2.2.1, hle⟩) hr0.2.2.2)
      ⟨fun h => h01 (.inl h), fun h => h01 (.inr (.inr (.inl h)))⟩
      ⟨fun h => h10 (.inr (.inl h)), fun h => h10 (.inr (.inr (.inr h)))⟩
  have hside_tHi : ¬ R₁.InInterior (r.1, R₀.tHi) := fun hin =>
    hside_t h1_unsat.2.1 (min_le_left _ _) (le_max_left _ _) hin
      (lt_of_le_of_lt hr0.2.2.1 (lt_of_not_ge fun hle =>
        hr1 ⟨hin.1.le, hin.2.1.le, hle, hr0.2.2.2.trans hin.2.2.2.le⟩)) hin.2.2.1
      ⟨fun h => h01 (.inr (.inl h)), fun h => h01 (.inr (.inr (.inr h)))⟩
      ⟨fun h => h10 (.inl h), fun h => h10 (.inr (.inr (.inl h)))⟩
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
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hrEX, hn, Nat.add_sub_cancel]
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
    have hS_le : S.card ≤ PL.card + PR.card + QR.card + QL.card + 12 := by
      have hS_sub : S ⊆ S_ur ∪ S_ul := fun R hRS => by
        obtain ⟨hRI, hRr⟩ := Finset.mem_filter.mp hRS
        rcases lt_or_gt_of_ne (hI.1 R hRI).1.1 with h | h <;>
          simp [S_ur, S_ul, hRI, hRr, h]
      have h1 : S_ur.card ≤ PL.card + PR.card + 6 := card_upRight_hit_le hI hrX
      have h2 : S_ul.card ≤ QR.card + QL.card + 6 := card_upLeft_hit_le hI hrX
      finset_card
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
    have hSI : S ⊆ I := Finset.filter_subset _ I
    have hI'_le : ((I \ S) ∪ N).card ≤ 12 * n := ih (Finset.insert_subset hrE hsub) hI' hn'
    finset_card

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

/-- Properties of the first entry `e` emitted by `funnelScan` from a `FunnelWindow` at index `k`. -/
private structure FunnelHeadSpec (xs : List α) (j : Fin xs.length) (k : ℕ)
    (lo hi : Option α) (hk_le : k ≤ j.val) (e : α × ℕ × Bool)
    (rest : List (α × ℕ × Bool)) : Prop where
  he_lt : e.2.1 < k
  he_val : xs[e.2.1]'(lt_of_lt_of_le he_lt (hk_le.trans j.isLt.le)) = e.1
  hsideF : e.2.2 = false → e.1 < xs[j] ∧ (∀ a, lo = some a → a < e.1)
  hsideT : e.2.2 = true → xs[j] < e.1 ∧ (∀ b, hi = some b → e.1 < b)
  hno : ∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) → xs[t]'(lt_trans ht j.isLt) ≠ xs[j]
  hskL : ∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
    xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) < xs[j] →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val),
      xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) ≤ xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) < xs[j]
  hskR : ∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
    xs[j] < xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) →
    ∃ (t' : ℕ) (_ : t < t') (ht' : t' < j.val), xs[j] < xs[t']'(lt_trans ht' j.isLt) ∧
      xs[t']'(lt_trans ht' j.isLt) ≤ xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le))
  hstrict : ∀ (t : ℕ), e.2.1 < t → (ht : t < j.val) →
    (e.2.2 = false → xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) < e.1) ∧
    (e.2.2 = true → xs[j] < xs[t]'(lt_trans ht j.isLt) → e.1 < xs[t]'(lt_trans ht j.isLt))
  hskipB : ∀ (t : ℕ), e.2.1 < t → (ht : t < k) →
    (xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) < xs[j] →
      ∀ a, lo = some a → xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) ≤ a) ∧
    (xs[j] < xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)) →
      ∀ b, hi = some b → b ≤ xs[t]'(lt_of_lt_of_le ht (hk_le.trans j.isLt.le)))
  hwF : e.2.2 = false → FunnelWindow xs j e.2.1 (some e.1) hi ∧
    rest = funnelScan xs[j] (some e.1) hi ((xs.take e.2.1).zipIdx.reverse)
  hwT : e.2.2 = true → FunnelWindow xs j e.2.1 lo (some e.1) ∧
    rest = funnelScan xs[j] lo (some e.1) ((xs.take e.2.1).zipIdx.reverse)

/-- Order-duality for `funnelScan`: reversing the key order (`αᵒᵈ`) swaps `lo`/`hi` and flips every
emitted `isRight` flag. -/
private theorem funnelScan_dual (x : α) (lo hi : Option α) (l : List (α × ℕ)) :
    funnelScan (α := αᵒᵈ) x hi lo l =
      (funnelScan x lo hi l).map fun e => (e.1, e.2.1, !e.2.2) := by
  induction l generalizing lo hi with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, idx⟩
    unfold funnelScan
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have h1 : OrderDual.toDual y ≠ OrderDual.toDual x := hlt.ne
      have h2 : ¬ (OrderDual.toDual y < OrderDual.toDual x) := not_lt_of_gt hlt
      have hall : Option.all (fun a : αᵒᵈ => decide (OrderDual.toDual y < a)) lo = lo.all (· < y) :=
        by cases lo <;> rfl
      change (if OrderDual.toDual y = OrderDual.toDual x then []
        else if OrderDual.toDual y < OrderDual.toDual x then _
        else if Option.all (fun a : αᵒᵈ => decide (OrderDual.toDual y < a)) lo then
          (y, idx, true) :: funnelScan (α := αᵒᵈ) x hi (some y) rest
        else funnelScan (α := αᵒᵈ) x hi lo rest) = _
      simp only [h1, h2, hlt.ne, hlt, hall, ↓reduceIte]
      by_cases hb : lo.all (· < y) = true
      · simp only [hb, ↓reduceIte, List.map_cons, Bool.not_false]
        exact congrArg _ (ih (some y) hi)
      · simp only [hb]; exact ih lo hi
    · change (if OrderDual.toDual y = OrderDual.toDual y then [] else _) = _
      simp only [↓reduceIte]; rfl
    · have h1 : OrderDual.toDual y ≠ OrderDual.toDual x := hgt.ne'
      have h2 : OrderDual.toDual y < OrderDual.toDual x := hgt
      have hall : Option.all (fun b : αᵒᵈ => decide (b < OrderDual.toDual y)) hi = hi.all (y < ·) :=
        by cases hi <;> rfl
      change (if OrderDual.toDual y = OrderDual.toDual x then []
        else if OrderDual.toDual y < OrderDual.toDual x then
          if Option.all (fun b : αᵒᵈ => decide (b < OrderDual.toDual y)) hi then
            (y, idx, false) :: funnelScan (α := αᵒᵈ) x (some y) lo rest
          else funnelScan (α := αᵒᵈ) x hi lo rest
        else _) = _
      simp only [h1, h2, hgt.ne', not_lt_of_gt hgt, hall, ↓reduceIte]
      by_cases hb : hi.all (y < ·) = true
      · simp only [hb, ↓reduceIte, List.map_cons, Bool.not_true]
        exact congrArg _ (ih lo (some y))
      · simp only [hb]; exact ih lo hi

/-- Order-duality for `FunnelWindow`: reversing key order (`αᵒᵈ`) swaps `lo` and `hi`. -/
private theorem FunnelWindow.toDual {xs : List α} {j : Fin xs.length} {k : ℕ} {lo hi : Option α}
    (hw : FunnelWindow xs j k lo hi) : FunnelWindow (α := αᵒᵈ) xs j k hi lo :=
  ⟨hw.hk_le, hw.no_eq, hw.hi_spec, hw.lo_spec⟩

/-- Inductive step of `funnelScan_head_spec` when `xs[k] < xs[j]`; the symmetric `xs[j] < xs[k]`
step invokes this same lemma on `OrderDual α`. -/
private theorem funnelScan_head_step_lt {xs : List α} {j : Fin xs.length} {k : ℕ}
    {lo hi : Option α} (hw : FunnelWindow xs j (k + 1) lo hi)
    (hlt : xs[k]'(lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)) < xs[j])
    {e : α × ℕ × Bool} {rest : List (α × ℕ × Bool)}
    (h : funnelScan xs[j] lo hi ((xs.take (k + 1)).zipIdx.reverse) = e :: rest)
    (ih : ∀ (lo' hi' : Option α) (hw' : FunnelWindow xs j k lo' hi'),
      funnelScan xs[j] lo' hi' ((xs.take k).zipIdx.reverse) = e :: rest →
      FunnelHeadSpec xs j k lo' hi' hw'.hk_le e rest) :
    FunnelHeadSpec xs j (k + 1) lo hi hw.hk_le e rest := by
  have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
  have hkj : k < j.val := Nat.lt_of_succ_le hw.hk_le
  rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
  simp only [hlt.ne, hlt, ↓reduceIte] at h
  by_cases hlo : lo.all (· < xs[k])
  · simp only [hlo, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    have hlo_lt : ∀ a, lo = some a → a < xs[k] := fun a ha => by subst ha; simpa using hlo
    have hprev_lt : ∀ (t : ℕ), k < t → (ht : t < j.val) →
        xs[t]'(lt_trans ht j.isLt) < xs[j] → xs[t]'(lt_trans ht j.isLt) < xs[k] := by
      intro t ht1 ht2 htx
      cases hlo_eq : lo with
      | none => exact (hw.lo_spec.1 hlo_eq t (Nat.succ_le_of_lt ht1) ht2 htx).elim
      | some a =>
        exact lt_of_le_of_lt
          ((hw.lo_spec.2 a hlo_eq).2.2 t (Nat.succ_le_of_lt ht1) ht2 htx) (hlo_lt a hlo_eq)
    have hw_next : FunnelWindow xs j k (some xs[k]) hi :=
      ⟨hkj.le, hw.step_no_eq hlt.ne, ⟨by simp, fun a ha => by
        obtain rfl := Option.some.inj ha
        exact ⟨hlt, ⟨k, le_rfl, hkj, rfl⟩, fun t ht1 ht2 htx => by
          rcases eq_or_lt_of_le ht1 with rfl | h
          exacts [le_rfl, (hprev_lt t h ht2 htx).le]⟩⟩,
        hw.step_hi_of_lt hlt⟩
    exact ⟨Nat.lt_succ_self k, rfl, fun _ => ⟨hlt, hlo_lt⟩, fun hf => Bool.noConfusion hf,
      fun t ht1 ht2 => hw.no_eq t (Nat.succ_le_of_lt ht1) ht2,
      fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
      fun t ht1 ht2 _ => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
      fun t ht1 ht2 => ⟨fun _ htx => hprev_lt t ht1 ht2 htx, fun hf => Bool.noConfusion hf⟩,
      fun t ht1 ht2 => (not_lt_of_ge (Nat.succ_le_of_lt ht1) ht2).elim,
      fun _ => ⟨hw_next, rfl⟩, fun hf => Bool.noConfusion hf⟩
  · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨a, ha_eq, hka⟩ : ∃ a, lo = some a ∧ xs[k] ≤ a := by
      cases hlo_eq : lo with
      | none => simp [hlo_eq] at hlo
      | some a =>
        simp only [hlo_eq, Option.all_some, decide_eq_true_eq, not_lt] at hlo
        exact ⟨a, rfl, hlo⟩
    obtain ⟨ha_lt, ⟨ta, hta1, hta2, hta_eq⟩, ha_max⟩ := hw.lo_spec.2 a ha_eq
    have hw_next : FunnelWindow xs j k lo hi :=
      ⟨hkj.le, hw.step_no_eq hlt.ne, ⟨fun h' => by simp [ha_eq] at h', fun a' ha' => by
        rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'
        exact ⟨ha_lt, ⟨ta, Nat.le_of_succ_le hta1, hta2, hta_eq⟩, fun t ht1 ht2 htx => by
          rcases eq_or_lt_of_le ht1 with rfl | h
          exacts [hka, ha_max t (Nat.succ_le_of_lt h) ht2 htx]⟩⟩, hw.step_hi_of_lt hlt⟩
    have hprev := ih lo hi hw_next h
    refine ⟨Nat.lt_succ_of_lt hprev.he_lt, hprev.he_val, hprev.hsideF, hprev.hsideT, hprev.hno,
      fun t ht1 ht2 htx => by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
        exacts [⟨ta, hta1, hta2, hta_eq.symm ▸ hka, hta_eq.symm ▸ ha_lt⟩, hprev.hskL t ht1 h htx],
      fun t ht1 ht2 htx => by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
        exacts [(lt_asymm hlt htx).elim, hprev.hskR t ht1 h htx],
      hprev.hstrict,
      fun t ht1 ht2 => by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht2) with rfl | h
        · exact ⟨fun _ a' ha' => by rw [ha_eq] at ha'; obtain rfl := Option.some.inj ha'; exact hka,
            fun hgt _ _ => (lt_asymm hlt hgt).elim⟩
        · exact hprev.hskipB t ht1 h,
      hprev.hwF, hprev.hwT⟩

/-- Specification of the first entry emitted by `funnelScan` from a valid `FunnelWindow`. -/
private theorem funnelScan_head_spec :
    ∀ (k : ℕ) {α : Type*} [LinearOrder α] (xs : List α) (j : Fin xs.length)
      (lo hi : Option α) (hw : FunnelWindow xs j k lo hi)
      {e : α × ℕ × Bool} {rest : List (α × ℕ × Bool)},
      funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e :: rest →
      FunnelHeadSpec xs j k lo hi hw.hk_le e rest := by
  intro k
  induction k with
  | zero =>
    intro α _ xs j lo hi _ e rest h
    simp [funnelScan] at h
  | succ k ih =>
    intro α _ xs j lo hi hw e rest h
    have hk_lt : k < xs.length := lt_of_lt_of_le (Nat.lt_succ_self k) (hw.hk_le.trans j.isLt.le)
    rcases lt_trichotomy xs[k] xs[j] with hlt | heq | hgt
    · exact funnelScan_head_step_lt hw hlt h fun lo' hi' hw' h' => ih xs j lo' hi' hw' h'
    · rw [take_zipIdx_reverse_succ xs hk_lt, funnelScan] at h
      simp [heq] at h
    · have hdual_eq : funnelScan (α := αᵒᵈ) xs[j] hi lo ((xs.take (k + 1)).zipIdx.reverse) =
          (e.1, e.2.1, !e.2.2) :: rest.map fun p => (p.1, p.2.1, !p.2.2) := by
        rw [funnelScan_dual, h, List.map_cons]
      have hd := funnelScan_head_step_lt (α := αᵒᵈ) hw.toDual hgt hdual_eq
        fun lo' hi' hw' h' => ih (α := αᵒᵈ) xs j lo' hi' hw' h'
      have hfinj : Function.Injective (fun p : α × ℕ × Bool => (p.1, p.2.1, !p.2.2)) :=
        fun ⟨_, _, _⟩ ⟨_, _, _⟩ he => by
          simp only [Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_not] at he
          exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2)
      exact ⟨hd.he_lt, hd.he_val,
        fun hf => hd.hsideT (by simp [hf]), fun ht => hd.hsideF (by simp [ht]), hd.hno,
        fun t ht1 ht2 htx => let ⟨t', h1, h2, a, b⟩ := hd.hskR t ht1 ht2 htx; ⟨t', h1, h2, b, a⟩,
        fun t ht1 ht2 hxt => let ⟨t', h1, h2, a, b⟩ := hd.hskL t ht1 ht2 hxt; ⟨t', h1, h2, b, a⟩,
        fun t ht1 ht2 => ⟨fun hf => (hd.hstrict t ht1 ht2).2 (by simp [hf]),
          fun ht => (hd.hstrict t ht1 ht2).1 (by simp [ht])⟩,
        fun t ht1 ht2 => ⟨(hd.hskipB t ht1 ht2).2, (hd.hskipB t ht1 ht2).1⟩,
        fun hf => let ⟨hw', hrest'⟩ := hd.hwT (by simp [hf])
          ⟨⟨hw'.hk_le, hw'.no_eq, hw'.hi_spec, hw'.lo_spec⟩,
            List.map_injective_iff.mpr hfinj
              (hrest'.trans (funnelScan_dual (α := α) xs[j] (some e.1) hi _))⟩,
        fun ht => let ⟨hw', hrest'⟩ := hd.hwF (by simp [ht])
          ⟨⟨hw'.hk_le, hw'.no_eq, hw'.hi_spec, hw'.lo_spec⟩,
            List.map_injective_iff.mpr hfinj
              (hrest'.trans (funnelScan_dual (α := α) xs[j] lo (some e.1) _))⟩⟩

/-- Base case of `funnelScan_adj_altPairSpec` when the leading entry has `isRight = false`;
the `isRight = true` case invokes this lemma on `OrderDual α`. -/
private theorem funnelScan_cons₂_false_altPairSpec {xs : List α} {j : Fin xs.length}
    {k : ℕ} {lo hi : Option α} (hw : FunnelWindow xs j k lo hi)
    {e₁ e₂ : α × ℕ × Bool} {rest' : List (α × ℕ × Bool)}
    (hL : funnelScan xs[j] lo hi ((xs.take k).zipIdx.reverse) = e₁ :: e₂ :: rest')
    (hb1 : e₁.2.2 = false) (hne : e₁.2.2 ≠ e₂.2.2) :
    AltPairSpec xs j e₁ e₂ := by
  have hb2 : e₂.2.2 = true := by
    cases hb2' : e₂.2.2
    · exact (hne (hb1.trans hb2'.symm)).elim
    · rfl
  have h1 := funnelScan_head_spec k xs j lo hi hw hL
  obtain ⟨hw1, hrest⟩ := h1.hwF hb1
  have h2 := funnelScan_head_spec e₁.2.1 xs j (some e₁.1) hi hw1 hrest.symm
  have h1lt : e₁.1 < xs[j] := (h1.hsideF hb1).1
  have h2gt : xs[j] < e₂.1 := (h2.hsideT hb2).1
  have hmin : min e₁.1 e₂.1 = e₁.1 := min_eq_left (lt_trans h1lt h2gt).le
  have hmax : max e₁.1 e₂.1 = e₂.1 := max_eq_right (lt_trans h1lt h2gt).le
  refine ⟨h2.he_lt, lt_of_lt_of_le h1.he_lt hw.hk_le, h1.he_val, h2.he_val, hne,
    ⟨fun _ => h1lt, fun h => Bool.noConfusion (hb1.symm.trans h)⟩,
    ⟨fun h => Bool.noConfusion (hb2.symm.trans h), fun _ => h2gt⟩, h2.hno,
    fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => ?_, fun t ht1 ht2 heq2 => ?_, h2.hskL, h2.hskR⟩
  · rw [hmin] at hlo_t; rw [hmax] at hhi_t
    rcases lt_trichotomy (xs[t]'(lt_trans ht2 j.isLt)) xs[j] with htx | heq | hxt
    · rcases lt_trichotomy t e₁.2.1 with hts | rfl | hst
      · exact not_le_of_gt hlo_t ((h2.hskipB t ht1 hts).1 htx e₁.1 rfl)
      · exact hlo_t.ne h1.he_val.symm
      · exact not_le_of_gt hlo_t ((h1.hstrict t hst ht2).1 hb1 htx).le
    · exact h2.hno t ht1 ht2 heq
    · exact not_lt_of_gt hhi_t ((h2.hstrict t ht1 ht2).2 hb2 hxt)
  · have hxt : xs[j] < xs[t]'(lt_trans ht2 j.isLt) := heq2.symm ▸ h2gt
    exact (heq2 ▸ (h2.hstrict t ht1 ht2).2 hb2 hxt).ne rfl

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
          cases hb1 : e₁.2.2 with
          | false => exact funnelScan_cons₂_false_altPairSpec hw hL hb1 hne
          | true =>
            have hL' : funnelScan (α := αᵒᵈ) xs[j] hi lo ((xs.take k).zipIdx.reverse) =
                (e₁.1, e₁.2.1, !e₁.2.2) :: (e₂.1, e₂.2.1, !e₂.2.2) ::
                  rest'.map fun p => (p.1, p.2.1, !p.2.2) := by
              rw [funnelScan_dual, hL, List.map_cons, List.map_cons]
            have hd := funnelScan_cons₂_false_altPairSpec (α := αᵒᵈ) hw.toDual hL'
              (by simp [hb1]) (by simpa using hne)
            exact ⟨hd.hs₂_lt_s₁, hd.hs₁_lt_j, hd.hy₁, hd.hy₂, hne,
              ⟨fun hf => Bool.noConfusion (hb1.symm.trans hf),
                fun ht => hd.hside₁.1 (by simp [ht])⟩,
              ⟨fun hf => hd.hside₂.2 (by simp [hf]), fun ht => (hne (hb1.trans ht.symm)).elim⟩,
              hd.hno_eq, fun t ht1 ht2 ⟨hlo_t, hhi_t⟩ => hd.hno_mid t ht1 ht2 ⟨hhi_t, hlo_t⟩,
              hd.hno_y₂,
              fun t ht1 ht2 htx =>
                let ⟨t', h1, h2, a, b⟩ := hd.hskip_right t ht1 ht2 htx; ⟨t', h1, h2, b, a⟩,
              fun t ht1 ht2 hxt =>
                let ⟨t', h1, h2, a, b⟩ := hd.hskip_left t ht1 ht2 hxt; ⟨t', h1, h2, b, a⟩⟩
    | succ i ih =>
      intro k lo hi hw L hL hi1 hne
      cases L with
      | nil => simp at hi1
      | cons e₀ rest =>
        have h0 := funnelScan_head_spec k xs j lo hi hw hL
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
        simp only [List.getElem_cons_succ] at hne ⊢
        cases hb0 : e₀.2.2 with
        | false =>
          obtain ⟨hw0, hrest⟩ := h0.hwF hb0
          exact ih e₀.2.1 (some e₀.1) hi hw0 rest hrest.symm hi1 hne
        | true =>
          obtain ⟨hw0, hrest⟩ := h0.hwT hb0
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
  obtain ⟨-, hv_gt, hv_le, hv_eq⟩ := Finset.mem_filter.mp (Finset.min'_mem cands hcands_ne)
  let u : Fin xs.length := ⟨e₂.2.1, by have := h.hs₂_lt_s₁; have := h.hs₁_lt_j; omega⟩
  let R : Rect α (Fin xs.length) := ⟨(e₂.1, u), (e₁.1, v)⟩
  have hxj : R.xLo < xs[j] ∧ xs[j] < R.xHi := by
    simp only [R, Rect.xLo, Rect.xHi]
    cases hb1 : e₁.2.2 <;> cases hb2 : e₂.2.2
    · exact (h.hside_ne (hb1.trans hb2.symm)).elim
    · have h1 := h.hside₁.1 hb1; have h2 := h.hside₂.2 hb2
      rw [min_eq_right (lt_trans h1 h2).le, max_eq_left (lt_trans h1 h2).le]
      exact ⟨h1, h2⟩
    · have h1 := h.hside₁.2 hb1; have h2 := h.hside₂.1 hb2
      rw [min_eq_left (lt_trans h2 h1).le, max_eq_right (lt_trans h2 h1).le]
      exact ⟨h2, h1⟩
    · exact (h.hside_ne (hb1.trans hb2.symm)).elim
  have hx_ne : e₂.1 ≠ e₁.1 := fun heq =>
    (lt_trans hxj.1 hxj.2).ne (by simp only [R, Rect.xLo, Rect.xHi, heq, min_self, max_self])
  have hv_min : ∀ (t : ℕ), e₂.2.1 < t → (ht2 : t < v.val) →
      xs[t]'(lt_trans ht2 v.isLt) ≠ e₁.1 := fun t ht1 ht2 heqt =>
    not_le_of_gt ht2 (Finset.min'_le cands ⟨t, lt_trans ht2 v.isLt⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, le_trans (Nat.le_of_lt ht2) hv_le, heqt⟩))
  have hunsat : R.UnsatisfiedIn (accessPoints xs) := by
    refine ⟨⟨hx_ne, Fin.lt_def.mpr hv_gt⟩,
      Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Prod.ext h.hy₂ rfl⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, Prod.ext hv_eq rfl⟩,
      fun p hp hcp => ?_⟩
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    rcases eq_or_lt_of_le hcp.2.2.1 with htu | htu
    · cases htu; exact .inl (Prod.ext h.hy₂ rfl)
    rcases eq_or_lt_of_le hcp.2.2.2 with htv | htv
    · cases htv; exact .inr (Prod.ext hv_eq rfl)
    have ht_j : t.val < j.val := lt_of_lt_of_le htv (hv_le.trans h.hs₁_lt_j.le)
    have hnot_end : xs[t] ≠ e₁.1 ∧ xs[t] ≠ e₂.1 :=
      ⟨hv_min t.val htu htv, h.hno_y₂ t.val htu ht_j⟩
    have hlo_lt : R.xLo < xs[t] := hcp.1.lt_of_ne fun he => by
      rcases min_choice e₂.1 e₁.1 with hm | hm <;> rw [Rect.xLo, hm] at he
      exacts [hnot_end.2 he.symm, hnot_end.1 he.symm]
    have hhi_lt : xs[t] < R.xHi := hcp.2.1.lt_of_ne fun he => by
      rcases max_choice e₂.1 e₁.1 with hm | hm <;> rw [Rect.xHi, hm] at he
      exacts [hnot_end.2 he, hnot_end.1 he]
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

/-- Combined chimney and no-repeat-bottom exclusion for a `FunnelRectWitness`. -/
private theorem FunnelRectWitness.not_between_or_bot {xs : List α} {j : Fin xs.length}
    {R : Rect α (Fin xs.length)} (w : FunnelRectWitness xs j R)
    {t : ℕ} (ht1 : R.bot.2.val < t) (ht2 : t < j.val)
    (hlo : R.xLo < xs[t]'(lt_trans ht2 j.isLt) ∨ xs[t]'(lt_trans ht2 j.isLt) = R.bot.1)
    (hhi : xs[t]'(lt_trans ht2 j.isLt) < R.xHi ∨ xs[t]'(lt_trans ht2 j.isLt) = R.bot.1) : False :=
  hlo.elim
    (fun h1 => hhi.elim (fun h2 => w.hchimney t ht1 ht2 ⟨h1, h2⟩) (w.hno_bot_later t ht1 ht2))
    (w.hno_bot_later t ht1 ht2)

/-- Right-corner independence for `FunnelRectWitness`: neither `(A.xHi, A.tHi)` nor
`(A.xHi, A.tLo)` lies in `B.InInterior`. -/
private theorem funnelRectWitness_not_rightCorner_inInterior {xs : List α}
    {jA jB : Fin xs.length} {A B : Rect α (Fin xs.length)}
    (wA : FunnelRectWitness xs jA A) (wB : FunnelRectWitness xs jB B) :
    ¬ B.InInterior (A.xHi, A.tHi) ∧ ¬ B.InInterior (A.xHi, A.tLo) := by
  have hpt_not : ∀ p ∈ accessPoints xs, ¬ B.InInterior p :=
    fun _ hp => Rect.not_inInterior_of_unsat wB.hunsat hp
  have hAlo_of : ∀ {p : α × Fin xs.length}, p ∈ accessPoints xs → xs[p.2] = p.1 →
      p.1 = A.xLo → B.InInterior (A.xHi, p.2) → A.xLo < B.xLo :=
    fun hpmem hpeq hpx ⟨_, hx2, ht1, ht2⟩ =>
      hpx ▸ funnelRectWitness_xLo_lt wB hpmem hpeq
        (hpx.symm ▸ lt_trans (lt_trans wA.hxj_mid.1 wA.hxj_mid.2) hx2) ht1 ht2
  have hBlo_contra : ∀ {q : α × Fin xs.length}, xs[q.2] = q.1 → q.1 = B.xLo →
      A.xLo < B.xLo → B.xLo < A.xHi → A.bot.2.val < q.2.val → q.2.val < jA.val → False :=
    fun {q} hqeq hqx hAlo hx1 h1 h2 =>
      wA.hchimney q.2.val h1 h2 ⟨hqeq.symm ▸ hqx.symm ▸ hAlo, hqeq.symm ▸ hqx.symm ▸ hx1⟩
  rcases lt_or_gt_of_ne wA.hvalid.1 with hltA | hgtA
  · have hAbot : A.bot.1 = A.xLo := (min_eq_left hltA.le).symm
    have hAtop : A.top.1 = A.xHi := (max_eq_right hltA.le).symm
    refine ⟨fun hin => hpt_not A.top wA.hunsat.2.2.1
      ((show (A.xHi, A.tHi) = A.top from Prod.ext hAtop.symm rfl) ▸ hin), fun hin => ?_⟩
    have hAlo_lt : A.xLo < B.xLo := hAlo_of wA.hunsat.2.1 wA.hbot_eq hAbot hin
    obtain ⟨hx1, hx2, ht1, ht2⟩ := hin
    rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
    · have hBbot : B.bot.1 = B.xLo := (min_eq_left hltB.le).symm
      obtain ⟨t', ht'1, ht'2, hAlo_le_t', ht'_lt_j2⟩ := wB.hskip_left A.bot.2.val ht1 ht2
        (wA.hbot_eq.symm ▸ hAbot.symm ▸ lt_trans hAlo_lt wB.hxj_mid.1)
      have hAlo_le_t'' : A.xLo ≤ xs[t']'(lt_trans ht'2 jB.isLt) := hAbot ▸ wA.hbot_eq ▸ hAlo_le_t'
      have ht'_lt_Blo : xs[t']'(lt_trans ht'2 jB.isLt) < B.xLo := lt_of_not_ge fun hge =>
        wB.not_between_or_bot (lt_trans ht1 ht'1) ht'2
          (hge.lt_or_eq.imp_right (·.symm.trans hBbot.symm))
          (.inl (lt_trans ht'_lt_j2 wB.hxj_mid.2))
      by_cases hj2_lt : jB.val ≤ A.top.2.val
      · exact wA.not_between_or_bot ht'1
          (lt_of_lt_of_le (lt_of_lt_of_le ht'2 hj2_lt) wA.hv_lt_j.le)
          (hAlo_le_t''.lt_or_eq.imp_right (·.symm.trans hAbot.symm))
          (.inl (lt_trans ht'_lt_Blo hx1))
      · exact wB.hchimney A.top.2.val (lt_trans ht1 wA.hvalid.2) (lt_of_not_ge hj2_lt)
          ⟨wA.htop_eq.symm ▸ hAtop.symm ▸ hx1, wA.htop_eq.symm ▸ hAtop.symm ▸ hx2⟩
    · have hv2_lt_v1 : B.top.2.val < A.top.2.val :=
        (funnelRectWitness_openX_not_t wB wA.hunsat.2.2.1 wA.htop_eq (hAtop ▸ hx1) (hAtop ▸ hx2)).2
          (lt_trans ht1 wA.hvalid.2)
      exact hBlo_contra wB.htop_eq (min_eq_right hgtB.le).symm hAlo_lt hx1 ht2
        (lt_trans hv2_lt_v1 wA.hv_lt_j)
  · have hAbot : A.bot.1 = A.xHi := (max_eq_left hgtA.le).symm
    have hAtop : A.top.1 = A.xLo := (min_eq_right hgtA.le).symm
    refine ⟨fun hin => ?_, fun hin => hpt_not A.bot wA.hunsat.2.1
      ((show (A.xHi, A.tLo) = A.bot from Prod.ext hAbot.symm rfl) ▸ hin)⟩
    have hAlo_lt : A.xLo < B.xLo := hAlo_of wA.hunsat.2.2.1 wA.htop_eq hAtop hin
    obtain ⟨hx1, hx2, ht1, ht2⟩ := hin
    have hu1_lt_u2 : A.bot.2.val < B.bot.2.val :=
      (funnelRectWitness_openX_not_t wB wA.hunsat.2.1 wA.hbot_eq (hAbot ▸ hx1) (hAbot ▸ hx2)).1
        (lt_trans wA.hvalid.2 ht2)
    rcases lt_or_gt_of_ne wB.hvalid.1 with hltB | hgtB
    · exact hBlo_contra wB.hbot_eq (min_eq_left hltB.le).symm hAlo_lt hx1 hu1_lt_u2
        (lt_trans ht1 wA.hv_lt_j)
    · by_cases hj12 : jA.val < jB.val
      · have hBbot : B.bot.1 = B.xHi := (max_eq_left hgtB.le).symm
        obtain ⟨t', ht'1, ht'2, hxj_t', ht'_le⟩ := wA.hskip_right B.bot.2.val hu1_lt_u2 ht1
          (wB.hbot_eq.symm ▸ hBbot.symm ▸ lt_trans wA.hxj_mid.2 hx2)
        have ht'_le_Bhi : xs[t']'(lt_trans ht'2 jA.isLt) ≤ B.xHi := hBbot ▸ wB.hbot_eq ▸ ht'_le
        have ht'_gt_Ahi : A.xHi < xs[t']'(lt_trans ht'2 jA.isLt) := lt_of_not_ge fun hle =>
          wA.not_between_or_bot (lt_trans hu1_lt_u2 ht'1) ht'2
            (.inl (lt_trans wA.hxj_mid.1 hxj_t'))
            (hle.lt_or_eq.imp_right (·.trans hAbot.symm))
        exact wB.not_between_or_bot ht'1 (lt_trans ht'2 hj12)
          (.inl (lt_trans hx1 ht'_gt_Ahi))
          (ht'_le_Bhi.lt_or_eq.imp_right (·.trans hBbot.symm))
      · exact hBlo_contra wB.htop_eq (min_eq_right hgtB.le).symm hAlo_lt hx1
          (lt_trans hu1_lt_u2 wB.hvalid.2) (lt_of_lt_of_le wB.hv_lt_j (not_lt.mp hj12))

/-- Any two `FunnelRectWitness` rectangles are independent: no corner of `R₁` lies in the strict
open interior of `R₂`. -/
private theorem funnelRectWitness_not_corner_inInterior {xs : List α}
    {j₁ j₂ : Fin xs.length} {R₁ R₂ : Rect α (Fin xs.length)}
    (w₁ : FunnelRectWitness xs j₁ R₁) (w₂ : FunnelRectWitness xs j₂ R₂) :
    ¬ R₁.HasCornerInInterior R₂ := by
  have hdual : ∀ {j : Fin xs.length} {R : Rect α (Fin xs.length)},
      FunnelRectWitness xs j R → FunnelRectWitness (α := αᵒᵈ) xs j R := fun {j R} w =>
    ⟨w.hv_lt_j, w.hvalid, w.hbot_eq, w.htop_eq, ⟨w.hxj_mid.2, w.hxj_mid.1⟩,
      ⟨w.hunsat.1, w.hunsat.2.1, w.hunsat.2.2.1,
        fun u hu hc => w.hunsat.2.2.2 u hu ((R.contains_dualX u).mp hc)⟩,
      fun t ht1 ht2 h => w.hchimney t ht1 ht2 ⟨h.2, h.1⟩, w.hno_bot_later,
      fun t ht1 ht2 h => let ⟨t', h1, h2, a, b⟩ := w.hskip_right t ht1 ht2 h; ⟨t', h1, h2, b, a⟩,
      fun t ht1 ht2 h => let ⟨t', h1, h2, a, b⟩ := w.hskip_left t ht1 ht2 h; ⟨t', h1, h2, b, a⟩⟩
  obtain ⟨hR_hi, hR_lo⟩ := funnelRectWitness_not_rightCorner_inInterior w₁ w₂
  obtain ⟨hL_hi, hL_lo⟩ := funnelRectWitness_not_rightCorner_inInterior (hdual w₁) (hdual w₂)
  rintro (h | h | h | h)
  exacts [hL_lo ((R₂.inInterior_dualX _).mpr h), hL_hi ((R₂.inInterior_dualX _).mpr h),
    hR_lo h, hR_hi h]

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
  let pairs : Finset (Σ j : Fin xs.length, Fin (funnelOf xs j).length) :=
    Finset.univ.sigma altIdx
  have hcard_pairs : pairs.card = wilberSecond xs := by
    rw [Finset.card_sigma, wilberSecond]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [funnelAlter, alternations_eq_card_filter]
    exact Finset.card_nbij' (fun i => i.cast (List.length_map _).symm)
      (fun k => k.cast (List.length_map _))
      (fun i hi => let ⟨_, h, hne⟩ := Finset.mem_filter.mp hi
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [Fin.val_cast, List.length_map] using h,
          by simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hne⟩)
      (fun k hk => let ⟨_, h, hne⟩ := Finset.mem_filter.mp hk
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa only [Fin.val_cast, List.length_map] using h,
          by simpa only [Fin.getElem_fin, Fin.val_cast, List.getElem_map] using hne⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hex_rect : ∀ (p : Σ j : Fin xs.length, Fin (funnelOf xs j).length) (hp : p ∈ pairs),
      ∃ R : Rect α (Fin xs.length), FunnelRectWitness xs p.1 R ∧
      R.bot.2.val = ((funnelOf xs p.1)[p.2.val + 1]'(
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1)).2.1 := fun p hp =>
    let ⟨_, hlt, hne⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
    let ⟨R, hwR, hbot⟩ := exists_funnelRectWitness
      (funnelScan_adj_altPairSpec xs p.1 p.1.val none none (funnelWindow_init xs p.1)
        p.2.val hlt hne)
    ⟨R, hwR, by rw [hbot]; rfl⟩
  choose rectF hwF hbotF using hex_rect
  let I : Finset (Rect α (Fin xs.length)) := pairs.attach.image fun p => rectF p.val p.property
  have hinj : Function.Injective (fun p : { p // p ∈ pairs } => rectF p.val p.property) := by
    rintro ⟨⟨j₁, i₁⟩, hp₁⟩ ⟨⟨j₂, i₂⟩, hp₂⟩ heq
    dsimp only at heq
    have hw₁ := hwF ⟨j₁, i₁⟩ hp₁
    have hw₂ : FunnelRectWitness xs j₂ (rectF ⟨j₁, i₁⟩ hp₁) := heq ▸ hwF ⟨j₂, i₂⟩ hp₂
    have hj_eq : j₁ = j₂ := by
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      exacts [(hw₂.hchimney j₁.val (lt_trans hw₁.hvalid.2 hw₁.hv_lt_j) hlt hw₁.hxj_mid).elim,
        Fin.ext heqj,
        (hw₁.hchimney j₂.val (lt_trans hw₂.hvalid.2 hw₂.hv_lt_j) hgt hw₂.hxj_mid).elim]
    subst hj_eq
    have hpw : (funnelOf xs j₁).Pairwise fun a b => b.2.1 < a.2.1 :=
      pairwise_funnelScan xs[j₁] none none _
        (pairwise_take_zipIdx_reverse xs j₁.val (Nat.le_of_lt j₁.isLt))
    have hlt₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
    have hlt₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
    have heq_idx : ((funnelOf xs j₁)[i₁.val + 1]'hlt₁).2.1 =
        ((funnelOf xs j₁)[i₂.val + 1]'hlt₂).2.1 := by
      rw [← hbotF ⟨j₁, i₁⟩ hp₁, ← hbotF ⟨j₁, i₂⟩ hp₂, heq]
    have hi_eq : i₁ = i₂ := Fin.ext (by_contra fun hne =>
      (Nat.lt_or_gt_of_ne hne).elim
        (fun h => ((List.pairwise_iff_getElem.mp hpw) (i₁.val + 1) (i₂.val + 1) hlt₁ hlt₂
          (by omega)).ne heq_idx.symm)
        fun h => ((List.pairwise_iff_getElem.mp hpw) (i₂.val + 1) (i₁.val + 1) hlt₂ hlt₁
          (by omega)).ne heq_idx)
    subst hi_eq; rfl
  have hI_indep : IndependentRects (accessPoints xs) I :=
    ⟨fun R hR => let ⟨⟨p, hp⟩, _, h⟩ := Finset.mem_image.mp hR; h ▸ (hwF p hp).hunsat,
     fun R₁ hR₁ R₂ hR₂ _ =>
       let ⟨⟨p₁, hp₁⟩, _, h1⟩ := Finset.mem_image.mp hR₁
       let ⟨⟨p₂, hp₂⟩, _, h2⟩ := Finset.mem_image.mp hR₂
       h1 ▸ h2 ▸ funnelRectWitness_not_corner_inInterior (hwF p₁ hp₁) (hwF p₂ hp₂)⟩
  have hbound := card_independentRects_le (accessPoints_subset_executionPoints e)
    (arborallySatisfied_executionPoints hT₀ e) hI_indep
  rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard_pairs, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (accessPoints_subset_executionPoints e),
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
