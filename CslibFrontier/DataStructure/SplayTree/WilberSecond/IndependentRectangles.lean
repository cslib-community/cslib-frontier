/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.WilberSecond.ArboralSatisfaction

/-!
# Independent Unsatisfied Rectangles Lower Bound

This module formalizes the geometric independent-rectangles lower bound of
[DemaineHarmonIaconoKanePatrascu2009]: if `X ⊆ E` are finite 2D point sets with `E` arborally
satisfied and `I` is a finite collection of independent unsatisfied rectangles over `X`, then
`I.card ≤ 12 * (E \ X).card` (`card_independentRects_le`).

## Implementation notes

* The geometric predicates `Rect.Valid`, `Rect.Contains`, `Rect.InInterior`, `Rect.UnsatisfiedIn`,
  and `IndependentRects` are defined as `Prop`-valued `structure`s with named fields rather than
  nested conjunctions, eliminating positional projection chains across both this module and the
  funnel-bound construction.
* The induction on `(E \ X).card` inserts one extra point `r ∈ E \ X` at a time and splits every
  hit rectangle `R ∈ I` (`R.Contains r`) into up to two sub-rectangles anchored at `r`. The
  up-right charging bound (`card_upRight_hit_le`) partitions hit rectangles by whether their
  point-corners lie off or on the axes through `r`, combining a non-crossing bipartite edge bound
  (`card_nonCrossing_le`) with three-interval overlap bounds (`card_three_ordered_subsets_le`);
  the up-left bound (`card_upLeft_hit_le`) is deduced by horizontal order-duality (`αᵒᵈ`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Rect`: axis-aligned rectangle spanned by `bot` and `top`.
* `Cslib.DataStructure.SplayTree.Rect.Valid`, `Rect.Contains`, `Rect.InInterior`,
  `Rect.HasCornerInInterior`, `Rect.UnsatisfiedIn`: geometric predicates on rectangles.
* `Cslib.DataStructure.SplayTree.IndependentRects`: independent unsatisfied rectangle collections.

## Main results

* `Cslib.DataStructure.SplayTree.card_independentRects_le`: `I.card ≤ 12 * (E \ X).card` for any
  arborally satisfied superset `E ⊇ X` and `IndependentRects X I`.

## References

* [DemaineHarmonIaconoKanePatrascu2009] Erik D. Demaine, Dion Harmon, John Iacono, Daniel M.
  Kane, and Mihai Pătraşcu, *The Geometry of Binary Search Trees*, SODA 2009, pp. 496–505 (cited
  at topic level; proceedings full text not inspected).
-/

public section

namespace Cslib.DataStructure.SplayTree

/-! ### Rectangles and Geometric Predicates -/

section RectDefs

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An axis-aligned rectangle spanned by a bottom point-corner `bot` and top point-corner `top`. -/
@[ext]
structure Rect (α β : Type*) where
  /-- Bottom point-corner `(x₁, t₁)`. -/
  bot : α × β
  /-- Top point-corner `(x₂, t₂)`. -/
  top : α × β
  deriving DecidableEq

namespace Rect

/-- Left `x`-coordinate of `R`. -/
@[expose] def xLo (R : Rect α β) : α := min R.bot.1 R.top.1

/-- Right `x`-coordinate of `R`. -/
@[expose] def xHi (R : Rect α β) : α := max R.bot.1 R.top.1

/-- Bottom `t`-coordinate of `R`. -/
@[expose] def tLo (R : Rect α β) : β := R.bot.2

/-- Top `t`-coordinate of `R`. -/
@[expose] def tHi (R : Rect α β) : β := R.top.2

/-- Non-degeneracy of a rectangle (`bot.1 ≠ top.1` and `bot.2 < top.2`). -/
structure Valid (R : Rect α β) : Prop where
  /-- The two defining point-corners have distinct `x`-coordinates. -/
  x_ne : R.bot.1 ≠ R.top.1
  /-- The bottom point-corner strictly precedes the top point-corner in time. -/
  t_lt : R.bot.2 < R.top.2

/-- Closed box membership in `R`. -/
structure Contains (R : Rect α β) (p : α × β) : Prop where
  /-- `p` lies on or to the right of `R.xLo`. -/
  xLo_le : R.xLo ≤ p.1
  /-- `p` lies on or to the left of `R.xHi`. -/
  le_xHi : p.1 ≤ R.xHi
  /-- `p` lies on or above `R.tLo`. -/
  tLo_le : R.tLo ≤ p.2
  /-- `p` lies on or below `R.tHi`. -/
  le_tHi : p.2 ≤ R.tHi

instance (R : Rect α β) (p : α × β) : Decidable (R.Contains p) :=
  decidable_of_iff (R.xLo ≤ p.1 ∧ p.1 ≤ R.xHi ∧ R.tLo ≤ p.2 ∧ p.2 ≤ R.tHi)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun h => ⟨h.xLo_le, h.le_xHi, h.tLo_le, h.le_tHi⟩⟩

/-- Strict open interior membership in `R`. -/
structure InInterior (R : Rect α β) (p : α × β) : Prop where
  /-- `p` lies strictly to the right of `R.xLo`. -/
  xLo_lt : R.xLo < p.1
  /-- `p` lies strictly to the left of `R.xHi`. -/
  lt_xHi : p.1 < R.xHi
  /-- `p` lies strictly above `R.tLo`. -/
  tLo_lt : R.tLo < p.2
  /-- `p` lies strictly below `R.tHi`. -/
  lt_tHi : p.2 < R.tHi

/-- `R₁` has one of its four geometric corners strictly inside the open interior of `R₂`. -/
@[expose] def HasCornerInInterior (R₁ R₂ : Rect α β) : Prop :=
  R₂.InInterior (R₁.xLo, R₁.tLo) ∨ R₂.InInterior (R₁.xLo, R₁.tHi) ∨
    R₂.InInterior (R₁.xHi, R₁.tLo) ∨ R₂.InInterior (R₁.xHi, R₁.tHi)

/-- `R` is valid, has both point-corners in `X`, and contains no other point of `X`. -/
structure UnsatisfiedIn (R : Rect α β) (X : Finset (α × β)) : Prop where
  /-- The rectangle is non-degenerate. -/
  valid : R.Valid
  /-- The bottom point-corner belongs to `X`. -/
  bot_mem : R.bot ∈ X
  /-- The top point-corner belongs to `X`. -/
  top_mem : R.top ∈ X
  /-- No point of `X` other than `R.bot` and `R.top` lies in the closed box of `R`. -/
  only_corners : ∀ u ∈ X, R.Contains u → u = R.bot ∨ u = R.top

private theorem contains_bot {R : Rect α β} (h : R.Valid) : R.Contains R.bot :=
  ⟨min_le_left _ _, le_max_left _ _, le_rfl, h.t_lt.le⟩

private theorem contains_top {R : Rect α β} (h : R.Valid) : R.Contains R.top :=
  ⟨min_le_right _ _, le_max_right _ _, h.t_lt.le, le_rfl⟩

private theorem contains_iff_of_upRight {R : Rect α β} (hu : R.bot.1 < R.top.1) (p : α × β) :
    R.Contains p ↔ R.bot.1 ≤ p.1 ∧ p.1 ≤ R.top.1 ∧ R.bot.2 ≤ p.2 ∧ p.2 ≤ R.top.2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, h.tLo_le, h.le_tHi⟩
    · exact (min_eq_left hu.le).symm.trans_le h.xLo_le
    · exact h.le_xHi.trans (max_eq_right hu.le).le
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨(min_eq_left hu.le).trans_le h1, h2.trans (max_eq_right hu.le).ge, h3, h4⟩

private theorem InInterior.contains {R : Rect α β} {p : α × β} (h : R.InInterior p) :
    R.Contains p :=
  ⟨h.xLo_lt.le, h.lt_xHi.le, h.tLo_lt.le, h.lt_tHi.le⟩

/-- An interior point of `R` shares no coordinate with a point-corner of `R`. -/
private theorem InInterior.ne_of_corner {R : Rect α β} {p c : α × β} (h : R.InInterior p)
    (hc : c = R.bot ∨ c = R.top) : p.1 ≠ c.1 ∧ p.2 ≠ c.2 := by
  rcases le_total R.bot.1 R.top.1 with hle | hle <;> rcases hc with rfl | rfl
  · exact ⟨((min_eq_left hle).ge.trans_lt h.xLo_lt).ne', h.tLo_lt.ne'⟩
  · exact ⟨(h.lt_xHi.trans_le (max_eq_right hle).le).ne, h.lt_tHi.ne⟩
  · exact ⟨(h.lt_xHi.trans_le (max_eq_left hle).le).ne, h.tLo_lt.ne'⟩
  · exact ⟨((min_eq_right hle).ge.trans_lt h.xLo_lt).ne', h.lt_tHi.ne⟩

/-- The four geometric corners of `R₁` are the points `(p.1, q.2)` for point-corners `p, q`. -/
private theorem hasCornerInInterior_iff {R₁ R₂ : Rect α β} :
    R₁.HasCornerInInterior R₂ ↔ ∃ p q, (p = R₁.bot ∨ p = R₁.top) ∧ (q = R₁.bot ∨ q = R₁.top) ∧
      R₂.InInterior (p.1, q.2) := by
  unfold HasCornerInInterior xLo xHi tLo tHi
  rcases le_total R₁.bot.1 R₁.top.1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact ⟨R₁.bot, R₁.bot, .inl rfl, .inl rfl, h1⟩
      · exact ⟨R₁.bot, R₁.top, .inl rfl, .inr rfl, h2⟩
      · exact ⟨R₁.top, R₁.bot, .inr rfl, .inl rfl, h3⟩
      · exact ⟨R₁.top, R₁.top, .inr rfl, .inr rfl, h4⟩
    · rintro ⟨_, _, rfl | rfl, rfl | rfl, hin⟩
      · exact .inl hin
      · exact .inr (.inl hin)
      · exact .inr (.inr (.inl hin))
      · exact .inr (.inr (.inr hin))
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (h1 | h2 | h3 | h4)
      · exact ⟨R₁.top, R₁.bot, .inr rfl, .inl rfl, h1⟩
      · exact ⟨R₁.top, R₁.top, .inr rfl, .inr rfl, h2⟩
      · exact ⟨R₁.bot, R₁.bot, .inl rfl, .inl rfl, h3⟩
      · exact ⟨R₁.bot, R₁.top, .inl rfl, .inr rfl, h4⟩
    · rintro ⟨_, _, rfl | rfl, rfl | rfl, hin⟩
      · exact .inr (.inr (.inl hin))
      · exact .inr (.inr (.inr hin))
      · exact .inl hin
      · exact .inr (.inl hin)

/-- No point of `X` lies in the strict open interior of a rectangle unsatisfied in `X`. -/
theorem not_inInterior_of_unsat {R : Rect α β} {X : Finset (α × β)}
    (hunsat : R.UnsatisfiedIn X) {p : α × β} (hp : p ∈ X) : ¬ R.InInterior p := by
  intro hint
  rcases hunsat.only_corners p hp hint.contains with rfl | rfl
  · exact hint.tLo_lt.ne rfl
  · exact hint.lt_tHi.ne rfl

/-- Horizontal order-duality (`αᵒᵈ`) preserves closed box membership on the same points. -/
theorem contains_dualX (R : Rect α β) (p : α × β) :
    Rect.Contains (α := αᵒᵈ) R p ↔ R.Contains p :=
  ⟨fun h => ⟨h.le_xHi, h.xLo_le, h.tLo_le, h.le_tHi⟩,
   fun h => ⟨h.le_xHi, h.xLo_le, h.tLo_le, h.le_tHi⟩⟩

/-- Horizontal order-duality (`αᵒᵈ`) preserves open interior membership. -/
theorem inInterior_dualX (R : Rect α β) (p : α × β) :
    Rect.InInterior (α := αᵒᵈ) R p ↔ R.InInterior p :=
  ⟨fun h => ⟨h.lt_xHi, h.xLo_lt, h.tLo_lt, h.lt_tHi⟩,
   fun h => ⟨h.lt_xHi, h.xLo_lt, h.tLo_lt, h.lt_tHi⟩⟩

end Rect

/-- `I` is a finite set of **independent unsatisfied rectangles** over `X`
([DemaineHarmonIaconoKanePatrascu2009]): every `R ∈ I` is unsatisfied in `X`, and no two
distinct rectangles in `I` place a geometric corner of one in the strict interior of the other. -/
structure IndependentRects (X : Finset (α × β)) (I : Finset (Rect α β)) : Prop where
  /-- Every rectangle in `I` is unsatisfied in `X`. -/
  unsatisfied : ∀ R ∈ I, R.UnsatisfiedIn X
  /-- No two distinct rectangles in `I` place a geometric corner of one in the strict interior of
  the other. -/
  noCornerInInterior : ∀ R₁ ∈ I, ∀ R₂ ∈ I, R₁ ≠ R₂ → ¬ R₁.HasCornerInInterior R₂

/-- Horizontal order-duality (`αᵒᵈ`) preserves `IndependentRects`. -/
private theorem IndependentRects.dualX {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) : IndependentRects (α := αᵒᵈ) X I where
  unsatisfied R hR :=
    let hu := hI.unsatisfied R hR
    ⟨hu.valid, hu.bot_mem, hu.top_mem,
      fun u huX hc => hu.only_corners u huX ((Rect.contains_dualX (α := α) R u).mp hc)⟩
  noCornerInInterior R₁ h1 R₂ h2 hne h := hI.noCornerInInterior R₁ h1 R₂ h2 hne <| by
    rcases h with h | h | h | h
    · exact .inr (.inr (.inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h)))
    · exact .inr (.inr (.inr ((Rect.inInterior_dualX (α := α) R₂ _).mp h)))
    · exact .inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h)
    · exact .inr (.inl ((Rect.inInterior_dualX (α := α) R₂ _).mp h))

end RectDefs

/-! ### Combinatorial Bounds -/

section CombinatorialBounds

/-- Non-crossing bipartite graph bound: a bipartite edge set `G ⊆ A ×ˢ B` on linearly ordered
vertex sets with no crossing pair `e₁.1 < e₂.1 ∧ e₁.2 < e₂.2` has at most `A.card + B.card`
edges. -/
private theorem card_nonCrossing_le {ι₁ ι₂ : Type*} [LinearOrder ι₁] [LinearOrder ι₂]
    {A : Finset ι₁} {B : Finset ι₂} {G : Finset (ι₁ × ι₂)}
    (hsub : G ⊆ A ×ˢ B)
    (hnc : ∀ e₁ ∈ G, ∀ e₂ ∈ G, ¬ (e₁.1 < e₂.1 ∧ e₁.2 < e₂.2)) :
    G.card ≤ A.card + B.card := by
  classical
  generalize hsum : A.card + B.card = n
  induction n generalizing A B G with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.mp (by omega)
    have hG : G = ∅ := Finset.subset_empty.mp (by simpa [hA] using hsub)
    simp [hG]
  | succ n ih =>
    by_cases hGne : G.Nonempty
    · -- Peel off `(a₀, b₀)` with minimum left endpoint `a₀` and maximum right endpoint `b₀`.
      have hA_img : (G.image Prod.fst).Nonempty := hGne.image _
      let a₀ := (G.image Prod.fst).min' hA_img
      let Ga := G.filter fun e => e.1 = a₀
      have hGa_ne : Ga.Nonempty :=
        let ⟨e, heG, hea⟩ := Finset.mem_image.mp (Finset.min'_mem _ hA_img)
        ⟨e, Finset.mem_filter.mpr ⟨heG, hea⟩⟩
      let b₀ := (Ga.image Prod.snd).max' (hGa_ne.image _)
      have he₀G : (a₀, b₀) ∈ G := by
        obtain ⟨⟨_, _⟩, heGa, rfl⟩ :=
          Finset.mem_image.mp (Finset.max'_mem (Ga.image Prod.snd) (hGa_ne.image _))
        obtain ⟨heG, rfl⟩ := Finset.mem_filter.mp heGa
        exact heG
      obtain ⟨ha₀A, hb₀B⟩ := Finset.mem_product.mp (hsub he₀G)
      have hstep : ∀ (A' : Finset ι₁) (B' : Finset ι₂), A'.card + B'.card = n →
          G.erase (a₀, b₀) ⊆ A' ×ˢ B' → G.card ≤ n + 1 := fun A' B' hsum' hsub' => by
        have hih := ih hsub' (fun e₁ he₁ e₂ he₂ =>
          hnc e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂)) hsum'
        have hcard : G.card = (G.erase (a₀, b₀)).card + 1 := (Finset.card_erase_add_one he₀G).symm
        omega
      -- Either `a₀` has degree 1 (delete `a₀` from `A`) or another edge at `a₀` blocks `b₀` from
      -- having any neighbor `> a₀` (delete `b₀` from `B`).
      by_cases huniq : ∀ e ∈ Ga, e = (a₀, b₀)
      · have hcardA : (A.erase a₀).card + B.card = n := by
          rw [Finset.card_erase_of_mem ha₀A]
          have := Finset.card_pos.mpr ⟨a₀, ha₀A⟩
          omega
        refine hstep (A.erase a₀) B hcardA fun e he => ?_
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
        have hcardB : A.card + (B.erase b₀).card = n := by
          rw [Finset.card_erase_of_mem hb₀B]
          have := Finset.card_pos.mpr ⟨b₀, hb₀B⟩
          omega
        refine hstep A (B.erase b₀) hcardB fun e he => ?_
        obtain ⟨hne, heG⟩ := Finset.mem_erase.mp he
        obtain ⟨he1, he2⟩ := Finset.mem_product.mp (hsub heG)
        refine Finset.mem_product.mpr ⟨he1, Finset.mem_erase.mpr ⟨fun heb => ?_, he2⟩⟩
        have ha_lt : a₀ < e.1 := lt_of_le_of_ne
          (Finset.min'_le (G.image Prod.fst) e.1 (Finset.mem_image.mpr ⟨e, heG, rfl⟩))
          fun hea => hne (Prod.ext hea.symm heb)
        exact hnc e₁ he₁G e heG ⟨he₁a.symm ▸ ha_lt, heb ▸ hb₁_lt⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hGne]
      simp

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

/-- Three ordered families of `x`-coordinates mapped from `A, B, C` into `P` have total image
cardinality at most `P.card + 2`. -/
private theorem card_three_ordered_images_le {α β γ : Type*} [LinearOrder α]
    {A B C : Finset γ} {g : γ → α × β} {P : Finset (α × β)}
    (hA : ∀ x ∈ A, g x ∈ P) (hB : ∀ x ∈ B, g x ∈ P) (hC : ∀ x ∈ C, g x ∈ P)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, (g y).1 < (g x).1 → False)
    (hBC : ∀ x ∈ B, ∀ y ∈ C, (g y).1 < (g x).1 → False)
    (hAC : ∀ x ∈ A, ∀ y ∈ C, (g y).1 < (g x).1 → False) :
    (A.image fun x => (g x).1).card + (B.image fun x => (g x).1).card +
      (C.image fun x => (g x).1).card ≤ P.card + 2 := by
  classical
  have hsub := fun {H : Finset γ} (hH : ∀ x ∈ H, g x ∈ P) =>
    Finset.image_subset_iff.mpr fun x hx => Finset.mem_image_of_mem Prod.fst (hH x hx)
  have hle : ∀ {H₁ H₂ : Finset γ},
      (∀ x ∈ H₁, ∀ y ∈ H₂, (g y).1 < (g x).1 → False) →
      ∀ a ∈ H₁.image fun x => (g x).1, ∀ b ∈ H₂.image fun x => (g x).1, a ≤ b :=
    fun h _ ha _ hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact not_lt.mp (h x hx y hy)
  exact (card_three_ordered_subsets_le (hsub hA) (hsub hB) (hsub hC) (hle hAB) (hle hBC)
    (hle hAC)).trans (Nat.add_le_add_right Finset.card_image_le 2)

/-- Consequences of a 2D antichain property for two points `c i` and `c j`: each point is
uniquely determined by either coordinate, and increasing `x` strictly decreases `y`. -/
private structure AntichainFacts {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    (c : ι → α × β) (i j : ι) : Prop where
  eq_of_fst : (c i).1 = (c j).1 → c i = c j
  eq_of_snd : (c i).2 = (c j).2 → c i = c j
  snd_gt_of_fst_lt : (c i).1 < (c j).1 → (c j).2 < (c i).2

/-- Derive `AntichainFacts` from coordinatewise incomparability on `S`. -/
private theorem antichainFacts_of_le {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {S : Finset ι} {c : ι → α × β}
    (h : ∀ i ∈ S, ∀ j ∈ S, (c i).1 ≤ (c j).1 → (c i).2 ≤ (c j).2 → c i = c j)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    AntichainFacts c i j where
  eq_of_fst e := by
    rcases le_total (c i).2 (c j).2 with hle | hle
    · exact h i hi j hj e.le hle
    · exact (h j hj i hi e.ge hle).symm
  eq_of_snd e := by
    rcases le_total (c i).1 (c j).1 with hle | hle
    · exact h i hi j hj hle e.le
    · exact (h j hj i hi hle e.ge).symm
  snd_gt_of_fst_lt hl :=
    lt_of_not_ge fun hle => hl.ne (congrArg Prod.fst (h i hi j hj hl.le hle))

end CombinatorialBounds

/-! ### Splitting Hit Rectangles and Charging Bound -/

section Splitting

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Up-right (`bot.1 < top.1`) rectangles in `I` containing `r`. -/
private def upRightHit (I : Finset (Rect α β)) (r : α × β) : Finset (Rect α β) :=
  I.filter fun R => R.Contains r ∧ R.bot.1 < R.top.1

/-- Bottom corners of `upRightHit I r` strictly southwest of `r`. -/
private def upRightSW (I : Finset (Rect α β)) (r : α × β) : Finset (α × β) :=
  ((upRightHit I r).image Rect.bot).filter fun p => p.1 < r.1 ∧ p.2 < r.2

/-- Top corners of `upRightHit I r` strictly northeast of `r`. -/
private def upRightNE (I : Finset (Rect α β)) (r : α × β) : Finset (α × β) :=
  ((upRightHit I r).image Rect.top).filter fun q => r.1 < q.1 ∧ r.2 < q.2

/-- Up-left (`top.1 < bot.1`) rectangles in `I` containing `r`. -/
private def upLeftHit (I : Finset (Rect α β)) (r : α × β) : Finset (Rect α β) :=
  I.filter fun R => R.Contains r ∧ R.top.1 < R.bot.1

/-- Bottom corners of `upLeftHit I r` strictly southeast of `r`. -/
private def upLeftSE (I : Finset (Rect α β)) (r : α × β) : Finset (α × β) :=
  ((upLeftHit I r).image Rect.bot).filter fun p => r.1 < p.1 ∧ p.2 < r.2

/-- Top corners of `upLeftHit I r` strictly northwest of `r`. -/
private def upLeftNW (I : Finset (Rect α β)) (r : α × β) : Finset (α × β) :=
  ((upLeftHit I r).image Rect.top).filter fun q => q.1 < r.1 ∧ r.2 < q.2

/-- Up-right rectangles hitting `r` whose both point-corners lie strictly off the axes through
`r`. -/
private def upRightInterior (I : Finset (Rect α β)) (r : α × β) :
    Finset (Rect α β) :=
  (upRightHit I r).filter fun R => R.bot ∈ upRightSW I r ∧ R.top ∈ upRightNE I r

/-- Replacement sub-rectangles anchored at `r` obtained from the four off-axis corner quadrants. -/
private def splitNewRects (I : Finset (Rect α β)) (r : α × β) :
    Finset (Rect α β) :=
  (upRightSW I r ∪ upLeftSE I r).image (fun p => Rect.mk p r) ∪
    (upRightNE I r ∪ upLeftNW I r).image (fun q => Rect.mk r q)

private theorem upRightHit_mem_I {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : R ∈ I :=
  (Finset.mem_filter.mp hR).1

private theorem upRightHit_contains {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : R.Contains r :=
  (Finset.mem_filter.mp hR).2.1

private theorem upRightHit_upRight {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : R.bot.1 < R.top.1 :=
  (Finset.mem_filter.mp hR).2.2

private theorem upRightHit_bot_fst_le {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : R.bot.1 ≤ r.1 :=
  ((Rect.contains_iff_of_upRight (upRightHit_upRight hR) r).mp (upRightHit_contains hR)).1

private theorem upRightHit_le_top_fst {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : r.1 ≤ R.top.1 :=
  ((Rect.contains_iff_of_upRight (upRightHit_upRight hR) r).mp (upRightHit_contains hR)).2.1

private theorem upRightHit_bot_snd_le {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : R.bot.2 ≤ r.2 :=
  (upRightHit_contains hR).tLo_le

private theorem upRightHit_le_top_snd {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) : r.2 ≤ R.top.2 :=
  (upRightHit_contains hR).le_tHi

/-- Any point `p ∈ X` lying inside an up-right rectangle `R ∈ I` containing `r ∉ X` with `p ≤ r`
coordinatewise must be `R.bot`. -/
private theorem upRight_eq_bot_of_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R : Rect α β} (hRI : R ∈ I) (hcR : R.Contains r) (huR : R.bot.1 < R.top.1)
    {p : α × β} (hpX : p ∈ X) (hcp : R.Contains p) (hpx : p.1 ≤ r.1) (hpt : p.2 ≤ r.2) :
    p = R.bot := by
  obtain ⟨_, hrx2, _, hrt2⟩ := (Rect.contains_iff_of_upRight huR r).mp hcR
  rcases (hI.unsatisfied R hRI).only_corners p hpX hcp with rfl | rfl
  · rfl
  · have hpr : R.top = r := Prod.ext (le_antisymm hpx hrx2) (le_antisymm hpt hrt2)
    exact (hr (hpr ▸ hpX)).elim

/-- Any point `p ∈ X` lying inside an up-right rectangle `R ∈ I` containing `r ∉ X` with `r ≤ p`
coordinatewise must be `R.top`. -/
private theorem upRight_eq_top_of_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R : Rect α β} (hRI : R ∈ I) (hcR : R.Contains r) (huR : R.bot.1 < R.top.1)
    {p : α × β} (hpX : p ∈ X) (hcp : R.Contains p) (hpx : r.1 ≤ p.1) (hpt : r.2 ≤ p.2) :
    p = R.top := by
  obtain ⟨hrx1, _, hrt1, _⟩ := (Rect.contains_iff_of_upRight huR r).mp hcR
  rcases (hI.unsatisfied R hRI).only_corners p hpX hcp with rfl | rfl
  · have hpr : R.bot = r := Prod.ext (le_antisymm hrx1 hpx) (le_antisymm hrt1 hpt)
    exact (hr (hpr ▸ hpX)).elim
  · rfl

/-- Bottom corners of `upRightHit I r` form an antichain. -/
private theorem upRightHit_bot_antichain {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R₁ R₂ : Rect α β} (h1 : R₁ ∈ upRightHit I r) (h2 : R₂ ∈ upRightHit I r) :
    AntichainFacts Rect.bot R₁ R₂ :=
  antichainFacts_of_le (S := upRightHit I r) (fun _ hA B hB hx ht =>
    (upRight_eq_bot_of_le hI hr (upRightHit_mem_I hA) (upRightHit_contains hA)
      (upRightHit_upRight hA) (hI.unsatisfied B (upRightHit_mem_I hB)).bot_mem
      ((Rect.contains_iff_of_upRight (upRightHit_upRight hA) _).mpr
        ⟨hx, (upRightHit_bot_fst_le hB).trans (upRightHit_le_top_fst hA),
          ht, (upRightHit_bot_snd_le hB).trans (upRightHit_le_top_snd hA)⟩)
      (upRightHit_bot_fst_le hB) (upRightHit_bot_snd_le hB)).symm) h1 h2

/-- Top corners of `upRightHit I r` form an antichain. -/
private theorem upRightHit_top_antichain {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X)
    {R₁ R₂ : Rect α β} (h1 : R₁ ∈ upRightHit I r) (h2 : R₂ ∈ upRightHit I r) :
    AntichainFacts Rect.top R₁ R₂ :=
  antichainFacts_of_le (S := upRightHit I r) (fun A hA _ hB hx ht =>
    upRight_eq_top_of_le hI hr (upRightHit_mem_I hB) (upRightHit_contains hB)
      (upRightHit_upRight hB) (hI.unsatisfied A (upRightHit_mem_I hA)).top_mem
      ((Rect.contains_iff_of_upRight (upRightHit_upRight hB) _).mpr
        ⟨(upRightHit_bot_fst_le hB).trans (upRightHit_le_top_fst hA), hx,
          (upRightHit_bot_snd_le hB).trans (upRightHit_le_top_snd hA), ht⟩)
      (upRightHit_le_top_fst hA) (upRightHit_le_top_snd hA)) h1 h2

/-- No geometric corner `(p.1, q.2)` of `R₂ ∈ upRightHit I r` lies strictly inside
`R₁ ∈ upRightHit I r`. -/
private theorem upRightHit_not_corner_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} {R₁ R₂ : Rect α β}
    (h1 : R₁ ∈ upRightHit I r) (h2 : R₂ ∈ upRightHit I r)
    {p q : α × β} (hp : p = R₂.bot ∨ p = R₂.top) (hq : q = R₂.bot ∨ q = R₂.top)
    (hx1 : R₁.bot.1 < p.1) (hx2 : p.1 < R₁.top.1)
    (ht1 : R₁.bot.2 < q.2) (ht2 : q.2 < R₁.top.2) : False := by
  by_cases he : R₂ = R₁
  · subst he
    rcases hp with rfl | rfl
    · exact lt_irrefl _ hx1
    · exact lt_irrefl _ hx2
  refine hI.noCornerInInterior R₂ (upRightHit_mem_I h2) R₁ (upRightHit_mem_I h1) he
    (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, ?_⟩)
  have hu := (upRightHit_upRight h1).le
  exact ⟨(min_eq_left hu).trans_lt hx1, hx2.trans_le (max_eq_right hu).ge, ht1, ht2⟩

/-- Each bottom corner of `R ∈ upRightHit I r` is either strictly southwest of `r` or lies on an
axis through `r`. -/
private theorem upRightHit_bot_cases {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) :
    R.bot ∈ upRightSW I r ∨ R.bot.1 = r.1 ∨ R.bot.2 = r.2 := by
  rcases (upRightHit_bot_fst_le hR).lt_or_eq with hx | hx
  · rcases (upRightHit_bot_snd_le hR).lt_or_eq with ht | ht
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hR, hx, ht⟩)
    · exact .inr (.inr ht)
  · exact .inr (.inl hx)

/-- Each top corner of `R ∈ upRightHit I r` is either strictly northeast of `r` or lies on an
axis through `r`. -/
private theorem upRightHit_top_cases {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ upRightHit I r) :
    R.top ∈ upRightNE I r ∨ R.top.1 = r.1 ∨ R.top.2 = r.2 := by
  rcases (upRightHit_le_top_fst hR).lt_or_eq with hx | hx
  · rcases (upRightHit_le_top_snd hR).lt_or_eq with ht | ht
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hR, hx, ht⟩)
    · exact .inr (.inr ht.symm)
  · exact .inr (.inl hx.symm)

/-- Hit rectangles with both point-corners strictly off the axes through `r` form a non-crossing
bipartite graph between their bottom and top `x`-coordinates. -/
private theorem card_upRightHit_interior_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    (upRightInterior I r).card ≤
      ((upRightInterior I r).image fun R => R.bot.1).card +
        ((upRightInterior I r).image fun R => R.top.1).card := by
  have hinj : Set.InjOn (fun R : Rect α β => (R.bot.1, R.top.1)) (upRightInterior I r) :=
    fun R₁ h1 R₂ h2 e =>
      Rect.ext
        ((upRightHit_bot_antichain hI hr (Finset.mem_filter.mp h1).1
          (Finset.mem_filter.mp h2).1).eq_of_fst (Prod.mk.inj e).1)
        ((upRightHit_top_antichain hI hr (Finset.mem_filter.mp h1).1
          (Finset.mem_filter.mp h2).1).eq_of_fst (Prod.mk.inj e).2)
  rw [← Finset.card_image_of_injOn hinj]
  refine card_nonCrossing_le (fun e he => ?_) fun e₁ he₁ e₂ he₂ ⟨hx1, hx2⟩ => ?_
  · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hR, Finset.mem_image_of_mem _ hR⟩
  · obtain ⟨R₁, h1, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨R₂, h2, rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨h1S, _, h1R⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
    have h2L_x : R₂.bot.1 < r.1 := (Finset.mem_filter.mp h2L).2.1
    have h1R_x : r.1 < R₁.top.1 := (Finset.mem_filter.mp h1R).2.1
    have h2R_t : r.2 < R₂.top.2 := (Finset.mem_filter.mp h2R).2.2
    exact upRightHit_not_corner_inInterior hI h1S h2S (.inl rfl) (.inr rfl) hx1
      (h2L_x.trans h1R_x) ((upRightHit_bot_snd_le h1S).trans_lt h2R_t)
      ((upRightHit_top_antichain hI hr h1S h2S).snd_gt_of_fst_lt hx2)

/-- At most two rectangles in `upRightHit I r` have both point-corners on the axes through `r`:
at most one with `bot.1 = r.1, top.2 = r.2` and at most one with `bot.2 = r.2, top.1 = r.1`. -/
private theorem card_upRightHit_axes_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    ((upRightHit I r).filter fun R => R.bot ∉ upRightSW I r ∧ R.top ∉ upRightNE I r).card ≤ 2 := by
  set Hbb := (upRightHit I r).filter fun R => R.bot ∉ upRightSW I r ∧ R.top ∉ upRightNE I r
  let Hbb₁ := Hbb.filter fun R => R.bot.1 = r.1
  let Hbb₂ := Hbb.filter fun R => R.bot.1 ≠ r.1
  have hsum : Hbb.card ≤ Hbb₁.card + Hbb₂.card :=
    (Finset.card_le_card fun R hR => if h : R.bot.1 = r.1
      then Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, h⟩)
      else Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, h⟩)).trans
      (Finset.card_union_le _ _)
  have hA : Hbb₁.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 => by
    obtain ⟨h1b, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h1S, _, h1R⟩ := Finset.mem_filter.mp h1b
    obtain ⟨h2b, e2⟩ := Finset.mem_filter.mp h2
    obtain ⟨h2S, _, h2R⟩ := Finset.mem_filter.mp h2b
    have htop := fun {R} (hRS : R ∈ upRightHit I r) (hR : R.top ∉ upRightNE I r)
        (eb : R.bot.1 = r.1) =>
      ((upRightHit_top_cases hRS).resolve_left hR).resolve_left fun h =>
        (upRightHit_upRight hRS).ne (eb.trans h.symm)
    exact Rect.ext ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_fst (e1.trans e2.symm))
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_snd
        ((htop h1S h1R e1).trans (htop h2S h2R e2).symm))
  have hB : Hbb₂.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 => by
    obtain ⟨h1b, n1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1b
    obtain ⟨h2b, n2⟩ := Finset.mem_filter.mp h2
    obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2b
    have hbot := fun {R} (hRS : R ∈ upRightHit I r) (hL : R.bot ∉ upRightSW I r)
        (nb : R.bot.1 ≠ r.1) =>
      ((upRightHit_bot_cases hRS).resolve_left hL).resolve_left nb
    have htop := fun {R} (hRS : R ∈ upRightHit I r) (hR : R.top ∉ upRightNE I r)
        (eb : R.bot.2 = r.2) =>
      ((upRightHit_top_cases hRS).resolve_left hR).resolve_right fun h =>
        (hI.unsatisfied R (upRightHit_mem_I hRS)).valid.t_lt.ne (eb.trans h.symm)
    exact Rect.ext
      ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_snd
        ((hbot h1S h1L n1).trans (hbot h2S h2L n2).symm))
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_fst
        ((htop h1S h1R (hbot h1S h1L n1)).trans (htop h2S h2R (hbot h2S h2L n2)).symm))
  omega

/-- Bound on the number of up-right (`bot.1 < top.1`) rectangles in `I` containing `r ∉ X`:
splitting them at `r` retains all but at most `6` rectangles. -/
private theorem card_upRight_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    (upRightHit I r).card ≤ (upRightSW I r).card + (upRightNE I r).card + 6 := by
  classical
  set S := upRightHit I r
  set PL := upRightSW I r
  set PR := upRightNE I r
  have hPL : ∀ {p}, p ∈ PL → p.1 < r.1 ∧ p.2 < r.2 := fun h => (Finset.mem_filter.mp h).2
  have hPR : ∀ {q}, q ∈ PR → r.1 < q.1 ∧ r.2 < q.2 := fun h => (Finset.mem_filter.mp h).2
  -- Phase 1: partition `S` by whether each point-corner is strictly off the axes through `r`.
  let H₀ := S.filter fun R => R.bot ∈ PL ∧ R.top ∈ PR
  let HL := S.filter fun R => R.bot ∈ PL ∧ R.top.1 = r.1
  let HB := S.filter fun R => R.bot ∈ PL ∧ R.top.2 = r.2
  let HR := S.filter fun R => R.bot.1 = r.1 ∧ R.top ∈ PR
  let HT := S.filter fun R => R.bot.2 = r.2 ∧ R.top ∈ PR
  let Hbb := S.filter fun R => R.bot ∉ PL ∧ R.top ∉ PR
  have hcover : S ⊆ H₀ ∪ HL ∪ HB ∪ HR ∪ HT ∪ Hbb := fun R hR => by
    simp only [Finset.mem_union]
    by_cases h1 : R.bot ∈ PL <;> by_cases h2 : R.top ∈ PR
    · exact .inl (.inl (.inl (.inl (.inl (Finset.mem_filter.mpr ⟨hR, h1, h2⟩)))))
    · exact ((upRightHit_top_cases hR).resolve_left h2).elim
        (fun h => .inl (.inl (.inl (.inl (.inr (Finset.mem_filter.mpr ⟨hR, h1, h⟩))))))
        fun h => .inl (.inl (.inl (.inr (Finset.mem_filter.mpr ⟨hR, h1, h⟩))))
    · exact ((upRightHit_bot_cases hR).resolve_left h1).elim
        (fun h => .inl (.inl (.inr (Finset.mem_filter.mpr ⟨hR, h, h2⟩))))
        fun h => .inl (.inr (Finset.mem_filter.mpr ⟨hR, h, h2⟩))
    · exact .inr (Finset.mem_filter.mpr ⟨hR, h1, h2⟩)
  have hScard : S.card ≤ H₀.card + HL.card + HB.card + HR.card + HT.card + Hbb.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _))
  -- Phase 2: inject the four single-axis parts into the `x`-coordinates of their off-axis corners.
  let A₀ := H₀.image fun R => R.bot.1
  let B₀ := H₀.image fun R => R.top.1
  let AL := HL.image fun R => R.bot.1
  let AB := HB.image fun R => R.bot.1
  let BR := HR.image fun R => R.top.1
  let BT := HT.image fun R => R.top.1
  have hH₀ : H₀.card ≤ A₀.card + B₀.card := card_upRightHit_interior_le hI hr
  have hHL : HL.card ≤ AL.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, _, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, _, e2⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_fst e)
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_fst (e1.trans e2.symm))).ge
  have hHB : HB.card ≤ AB.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, _, e1⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, _, e2⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_fst e)
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_snd (e1.trans e2.symm))).ge
  have hHR : HR.card ≤ BR.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, e1, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, e2, _⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_fst (e1.trans e2.symm))
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_fst e)).ge
  have hHT : HT.card ≤ BT.card := (Finset.card_image_of_injOn fun R₁ h1 R₂ h2 e => by
    obtain ⟨h1S, e1, _⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2S, e2, _⟩ := Finset.mem_filter.mp h2
    exact Rect.ext ((upRightHit_bot_antichain hI hr h1S h2S).eq_of_snd (e1.trans e2.symm))
      ((upRightHit_top_antichain hI hr h1S h2S).eq_of_fst e)).ge
  -- Phase 3: `AB ≤ A₀ ≤ AL` inside `PL` and `BR ≤ B₀ ≤ BT` inside `PR`, plus `Hbb.card ≤ 2`.
  have hPL_bound : AB.card + A₀.card + AL.card ≤ PL.card + 2 :=
    card_three_ordered_images_le (g := Rect.bot) (fun _ hR => (Finset.mem_filter.mp hR).2.1)
      (fun _ hR => (Finset.mem_filter.mp hR).2.1) (fun _ hR => (Finset.mem_filter.mp hR).2.1)
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
        exact upRightHit_not_corner_inInterior hI h2S h1S (.inl rfl) (.inr rfl) hlt
          ((hPL h1L).1.trans (hPR h2R).1) (e1 ▸ (hPL h2L).2) (e1 ▸ (hPR h2R).2))
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
        exact upRightHit_not_corner_inInterior hI h2S h1S (.inl rfl) (.inr rfl) hlt
          (e2 ▸ (hPL h1L).1) ((hPL h2L).2.trans (hPR h1R).2)
          ((upRightHit_top_antichain hI hr h2S h1S).snd_gt_of_fst_lt (e2 ▸ (hPR h1R).1)))
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, h1L, e1⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, h2L, e2⟩ := Finset.mem_filter.mp h2
        have ht2 : r.2 < R₂.top.2 := (upRightHit_le_top_snd h2S).lt_of_ne fun h =>
          hr (Prod.ext e2.symm h ▸ (hI.unsatisfied R₂ (upRightHit_mem_I h2S)).top_mem)
        exact upRightHit_not_corner_inInterior hI h2S h1S (.inl rfl) (.inr rfl) hlt
          (e2 ▸ (hPL h1L).1) (e1 ▸ (hPL h2L).2) (e1 ▸ ht2))
  have hPR_bound : BR.card + B₀.card + BT.card ≤ PR.card + 2 :=
    card_three_ordered_images_le (g := Rect.top) (fun _ hR => (Finset.mem_filter.mp hR).2.2)
      (fun _ hR => (Finset.mem_filter.mp hR).2.2) (fun _ hR => (Finset.mem_filter.mp hR).2.2)
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, e1, h1R⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, h2L, h2R⟩ := Finset.mem_filter.mp h2
        exact upRightHit_not_corner_inInterior hI h2S h1S (.inl rfl) (.inr rfl)
          (e1 ▸ (hPL h2L).1) (e1 ▸ (hPR h2R).1) ((hPL h2L).2.trans (hPR h1R).2)
          ((upRightHit_top_antichain hI hr h2S h1S).snd_gt_of_fst_lt hlt))
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, h1L, h1R⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, e2, h2R⟩ := Finset.mem_filter.mp h2
        exact upRightHit_not_corner_inInterior hI h1S h2S (.inr rfl) (.inl rfl)
          ((hPL h1L).1.trans (hPR h2R).1) hlt (e2 ▸ (hPL h1L).2) (e2 ▸ (hPR h1R).2))
      (fun R₁ h1 R₂ h2 hlt => by
        obtain ⟨h1S, e1, h1R⟩ := Finset.mem_filter.mp h1
        obtain ⟨h2S, e2, h2R⟩ := Finset.mem_filter.mp h2
        have hb2 : R₁.bot.2 < r.2 := (upRightHit_bot_snd_le h1S).lt_of_ne fun h =>
          hr (Prod.ext e1 h ▸ (hI.unsatisfied R₁ (upRightHit_mem_I h1S)).bot_mem)
        exact upRightHit_not_corner_inInterior hI h1S h2S (.inr rfl) (.inl rfl)
          (e1 ▸ (hPR h2R).1) hlt (e2 ▸ hb2) (e2 ▸ (hPR h1R).2))
  have hHbb : Hbb.card ≤ 2 := card_upRightHit_axes_le hI hr
  omega

/-- Horizontal order-duality identifies `upRightHit` over `αᵒᵈ` with `upLeftHit` over `α`. -/
private theorem upRightHit_dualX (I : Finset (Rect α β)) (r : α × β) :
    upRightHit (α := αᵒᵈ) I (OrderDual.toDual r.1, r.2) =
      (@upLeftHit α β _ _ I r : Finset (Rect αᵒᵈ β)) := by
  ext R
  let R₀ : Rect α β := R
  let I' : Finset (Rect αᵒᵈ β) := I
  let r' : αᵒᵈ × β := (OrderDual.toDual r.1, r.2)
  change R ∈ upRightHit I' r' ↔ R₀ ∈ upLeftHit I r
  rw [upRightHit, upLeftHit, Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ => and_congr (@Rect.contains_dualX α β _ _ R₀ r) Iff.rfl

/-- Horizontal order-duality identifies `upRightSW` over `αᵒᵈ` with `upLeftSE` over `α`. -/
private theorem upRightSW_dualX (I : Finset (Rect α β)) (r : α × β) :
    upRightSW (α := αᵒᵈ) I (OrderDual.toDual r.1, r.2) =
      (@upLeftSE α β _ _ I r : Finset (αᵒᵈ × β)) := by
  ext p
  let p₀ : α × β := p
  let I' : Finset (Rect αᵒᵈ β) := I
  let r' : αᵒᵈ × β := (OrderDual.toDual r.1, r.2)
  have hS : upRightHit I' r' = (@upLeftHit α β _ _ I r : Finset (Rect αᵒᵈ β)) :=
    upRightHit_dualX I r
  change p ∈ upRightSW I' r' ↔ p₀ ∈ upLeftSE I r
  rw [upRightSW, upLeftSE, Finset.mem_filter, Finset.mem_filter, hS]
  rfl

/-- Horizontal order-duality identifies `upRightNE` over `αᵒᵈ` with `upLeftNW` over `α`. -/
private theorem upRightNE_dualX (I : Finset (Rect α β)) (r : α × β) :
    upRightNE (α := αᵒᵈ) I (OrderDual.toDual r.1, r.2) =
      (@upLeftNW α β _ _ I r : Finset (αᵒᵈ × β)) := by
  ext q
  let q₀ : α × β := q
  let I' : Finset (Rect αᵒᵈ β) := I
  let r' : αᵒᵈ × β := (OrderDual.toDual r.1, r.2)
  have hS : upRightHit I' r' = (@upLeftHit α β _ _ I r : Finset (Rect αᵒᵈ β)) :=
    upRightHit_dualX I r
  change q ∈ upRightNE I' r' ↔ q₀ ∈ upLeftNW I r
  rw [upRightNE, upLeftNW, Finset.mem_filter, Finset.mem_filter, hS]
  rfl

/-- Mirror bound on up-left (`top.1 < bot.1`) rectangles containing `r ∉ X`, deduced by
horizontal order-duality (`αᵒᵈ`) from `card_upRight_hit_le`. -/
private theorem card_upLeft_hit_le {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hr : r ∉ X) :
    (upLeftHit I r).card ≤ (upLeftSE I r).card + (upLeftNW I r).card + 6 := by
  have hdual := card_upRight_hit_le (α := αᵒᵈ) (I := I)
    (r := (OrderDual.toDual r.1, r.2)) hI.dualX hr
  rwa [upRightHit_dualX, upRightSW_dualX, upRightNE_dualX] at hdual

private theorem not_xLo_split_inInterior {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {R₀ R₁ : Rect α β} (h0 : R₀ ∈ I) (h1 : R₁ ∈ I)
    {r : α × β} (hr0 : R₀.Contains r) (hr1 : ¬ R₁.Contains r) :
    ¬ R₁.InInterior (R₀.xLo, r.2) := by
  have hne : R₀ ≠ R₁ := fun h => hr1 (h ▸ hr0)
  have h01 := hI.noCornerInInterior R₀ h0 R₁ h1 hne
  have h10 := hI.noCornerInInterior R₁ h1 R₀ h0 hne.symm
  have h0_unsat := hI.unsatisfied R₀ h0
  have h1_unsat := hI.unsatisfied R₁ h1
  intro ⟨hx1, hx2, ht1, ht2⟩
  -- Since `r ∉ R₁`, `R₁.xHi` must lie strictly between `R₀.xLo` and `R₀.xHi`.
  have hxhi : R₁.xHi < r.1 := lt_of_not_ge fun hle =>
    hr1 ⟨hx1.le.trans hr0.xLo_le, hle, ht1.le, ht2.le⟩
  have hxhi_lt : R₁.xHi < R₀.xHi := lt_of_lt_of_le hxhi hr0.le_xHi
  have hxhi_gt : R₀.xLo < R₁.xHi := hx2
  -- Independence forces the vertical spans of `R₀` and `R₁` to coincide.
  by_cases htl1 : R₁.tLo < R₀.tLo
  · exact h01 (.inl ⟨hx1, hx2, htl1, lt_of_le_of_lt hr0.tLo_le ht2⟩)
  by_cases hth1 : R₀.tHi < R₁.tHi
  · exact h01 (.inr (.inl ⟨hx1, hx2, lt_of_lt_of_le ht1 hr0.le_tHi, hth1⟩))
  by_cases htl0 : R₀.tLo < R₁.tLo
  · exact h10 (.inr (.inr (.inl ⟨hxhi_gt, hxhi_lt, htl0, lt_of_lt_of_le ht1 hr0.le_tHi⟩)))
  by_cases hth0 : R₁.tHi < R₀.tHi
  · exact h10 (.inr (.inr (.inr ⟨hxhi_gt, hxhi_lt, lt_of_le_of_lt hr0.tLo_le ht2, hth0⟩)))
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
  -- The rightmost point-corner of `R₁` falls strictly between `R₀.xLo` and `R₀.xHi` inside `R₀`.
  rcases lt_or_gt_of_ne h1_unsat.valid.x_ne with hlt1 | hgt1
  · have htop1_x : R₁.top.1 = R₁.xHi := (max_eq_right hlt1.le).symm
    have hcont0 : R₀.Contains R₁.top :=
      ⟨htop1_x ▸ hxhi_gt.le, htop1_x ▸ hxhi_lt.le,
        htl_eq ▸ h1_unsat.valid.t_lt.le, hth_eq ▸ le_rfl⟩
    exact hnot_xmid R₁.top (h0_unsat.only_corners R₁.top h1_unsat.top_mem hcont0)
      ⟨htop1_x ▸ hxhi_gt, htop1_x ▸ hxhi_lt⟩
  · have hbot1_x : R₁.bot.1 = R₁.xHi := (max_eq_left hgt1.le).symm
    have hcont0 : R₀.Contains R₁.bot :=
      ⟨hbot1_x ▸ hxhi_gt.le, hbot1_x ▸ hxhi_lt.le,
        htl_eq ▸ le_rfl, hth_eq ▸ h1_unsat.valid.t_lt.le⟩
    exact hnot_xmid R₁.bot (h0_unsat.only_corners R₁.bot h1_unsat.bot_mem hcont0)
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
  have h01 := hI.noCornerInInterior R₀ h0 R₁ h1 hne
  have h10 := hI.noCornerInInterior R₁ h1 R₀ h0 hne.symm
  have h0_unsat := hI.unsatisfied R₀ h0
  have h1_unsat := hI.unsatisfied R₁ h1
  -- Exclude the left and right edge-split points using `not_xLo_split_inInterior` and duality.
  have hside_xLo : ¬ R₁.InInterior (R₀.xLo, r.2) :=
    not_xLo_split_inInterior hI h0 h1 hr0 hr1
  have hside_xHi : ¬ R₁.InInterior (R₀.xHi, r.2) := fun hin =>
    not_xLo_split_inInterior (α := αᵒᵈ) hI.dualX h0 h1 ((R₀.contains_dualX r).mpr hr0)
      (fun hc => hr1 ((R₁.contains_dualX r).mp hc)) ((R₁.inInterior_dualX _).mpr hin)
  -- Exclude the bottom and top edge-split points via a shared horizontal-span equality argument.
  have hside_t : ∀ {t₀ : β} {c : α × β}, c ∈ X → R₁.xLo ≤ c.1 → c.1 ≤ R₁.xHi →
      R₁.InInterior (r.1, t₀) → R₀.tLo < c.2 → c.2 < R₀.tHi →
      (¬ R₁.InInterior (R₀.xLo, t₀) ∧ ¬ R₁.InInterior (R₀.xHi, t₀)) →
      (¬ R₀.InInterior (R₁.xLo, c.2) ∧ ¬ R₀.InInterior (R₁.xHi, c.2)) → False := by
    intro t₀ c hcX hcx1 hcx2 ⟨hx1, hx2, ht1, ht2⟩ hct1 hct2 ⟨hL1, hR1⟩ ⟨hL0, hR0⟩
    have hxl_eq : R₀.xLo = R₁.xLo := le_antisymm
      (le_of_not_gt fun h => hL1 ⟨h, lt_of_le_of_lt hr0.xLo_le hx2, ht1, ht2⟩)
      (le_of_not_gt fun h => hL0 ⟨h, lt_of_lt_of_le hx1 hr0.le_xHi, hct1, hct2⟩)
    have hxh_eq : R₀.xHi = R₁.xHi := le_antisymm
      (le_of_not_gt fun h => hR0 ⟨lt_of_le_of_lt hr0.xLo_le hx2, h, hct1, hct2⟩)
      (le_of_not_gt fun h => hR1 ⟨lt_of_lt_of_le hx1 hr0.le_xHi, h, ht1, ht2⟩)
    rcases h0_unsat.only_corners c hcX ⟨hxl_eq ▸ hcx1, hxh_eq ▸ hcx2, hct1.le, hct2.le⟩ with
      rfl | rfl
    · exact hct1.ne rfl
    · exact hct2.ne rfl
  have hside_tLo : ¬ R₁.InInterior (r.1, R₀.tLo) := fun hin =>
    hside_t h1_unsat.top_mem (min_le_right _ _) (le_max_right _ _) hin hin.lt_tHi
      (lt_of_lt_of_le (lt_of_not_ge fun hle =>
        hr1 ⟨hin.xLo_lt.le, hin.lt_xHi.le, hin.tLo_lt.le.trans hr0.tLo_le, hle⟩) hr0.le_tHi)
      ⟨fun h => h01 (.inl h), fun h => h01 (.inr (.inr (.inl h)))⟩
      ⟨fun h => h10 (.inr (.inl h)), fun h => h10 (.inr (.inr (.inr h)))⟩
  have hside_tHi : ¬ R₁.InInterior (r.1, R₀.tHi) := fun hin =>
    hside_t h1_unsat.bot_mem (min_le_left _ _) (le_max_left _ _) hin
      (lt_of_le_of_lt hr0.tLo_le (lt_of_not_ge fun hle =>
        hr1 ⟨hin.xLo_lt.le, hin.lt_xHi.le, hle, hr0.le_tHi.trans hin.lt_tHi.le⟩)) hin.tLo_lt
      ⟨fun h => h01 (.inr (.inl h)), fun h => h01 (.inr (.inr (.inr h)))⟩
      ⟨fun h => h10 (.inl h), fun h => h10 (.inr (.inr (.inl h)))⟩
  -- Dispatch the 9 grid points `(p.1, q.2)`.
  intro hin
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact h01 (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, hin⟩)
  · have hx : p.1 = R₀.xLo ∨ p.1 = R₀.xHi := by
      simp only [Rect.xLo, Rect.xHi]
      rcases hp with rfl | rfl <;> rcases le_total R₀.bot.1 R₀.top.1 with h | h <;> simp [h]
    rcases hx with hx | hx <;> rw [hx, hq] at hin
    · exact hside_xLo hin
    · exact hside_xHi hin
  · rw [hp] at hin
    rcases hq with rfl | rfl
    · exact hside_tLo hin
    · exact hside_tHi hin
  · rw [hp, hq] at hin
    exact hr1 hin.contains

/-- Properties of a sub-rectangle `R` obtained by splitting `R₀ ∈ I` at `r ∉ X`. -/
private structure SplitRectProp (X : Finset (α × β)) (R₀ R : Rect α β) (r : α × β) : Prop where
  contains_r : R.Contains r
  r_is_corner : r = R.bot ∨ r = R.top
  corners_on_grid : ∀ p, p = R.bot ∨ p = R.top → (p = R₀.bot ∨ p = R₀.top) ∨ p = r
  interior_subset : ∀ p, R.InInterior p → R₀.InInterior p
  unsatisfied : R.UnsatisfiedIn (Insert.insert r X)

/-- Splitting `R₀ ∈ I` at a point `r ∉ X` of `R₀`: the rectangle `R` spanned by a point-corner of
`R₀` and `r` satisfies `SplitRectProp`. -/
private theorem split_rect {X : Finset (α × β)} {I : Finset (Rect α β)} (hI : IndependentRects X I)
    {R₀ R : Rect α β} (h0 : R₀ ∈ I) {r : α × β} (hr : r ∉ X) (hr0 : R₀.Contains r)
    (hR : (R = ⟨R₀.bot, r⟩ ∧ R₀.bot.1 ≠ r.1 ∧ R₀.bot.2 < r.2) ∨
      (R = ⟨r, R₀.top⟩ ∧ r.1 ≠ R₀.top.1 ∧ r.2 < R₀.top.2)) :
    SplitRectProp X R₀ R r := by
  have hu0 := hI.unsatisfied R₀ h0
  have hx : r.1 ∈ Set.uIcc R₀.bot.1 R₀.top.1 := ⟨hr0.xLo_le, hr0.le_xHi⟩
  have hbox_x : R₀.xLo ≤ R.xLo ∧ R.xHi ≤ R₀.xHi := by
    rcases hR with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Set.uIcc_subset_uIcc_iff_le'.1 (Set.uIcc_subset_uIcc_left hx)
    · exact Set.uIcc_subset_uIcc_iff_le'.1 (Set.uIcc_subset_uIcc_right hx)
  have hbox_t : R₀.tLo ≤ R.tLo ∧ R.tHi ≤ R₀.tHi := by
    rcases hR with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨le_rfl, hr0.le_tHi⟩
    · exact ⟨hr0.tLo_le, le_rfl⟩
  have hsub : ∀ u, R.Contains u → R₀.Contains u := fun _ hu =>
    ⟨hbox_x.1.trans hu.xLo_le, hu.le_xHi.trans hbox_x.2,
      hbox_t.1.trans hu.tLo_le, hu.le_tHi.trans hbox_t.2⟩
  have hint : ∀ p, R.InInterior p → R₀.InInterior p := fun _ hp =>
    ⟨hbox_x.1.trans_lt hp.xLo_lt, hp.lt_xHi.trans_le hbox_x.2,
      hbox_t.1.trans_lt hp.tLo_lt, hp.lt_tHi.trans_le hbox_t.2⟩
  -- The point-corner of `R₀` other than the one `R` keeps would have to coincide with `r`.
  rcases hR with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine ⟨Rect.contains_top ⟨h1, h2⟩, .inr rfl, ?_, hint, ⟨⟨h1, h2⟩,
      Finset.mem_insert_of_mem hu0.bot_mem, Finset.mem_insert_self _ _, fun u hu hcu => ?_⟩⟩
    · rintro p (rfl | rfl)
      · exact .inl (.inl rfl)
      · exact .inr rfl
    · rcases Finset.mem_insert.mp hu with rfl | huX
      · exact .inr rfl
      rcases hu0.only_corners u huX (hsub u hcu) with rfl | rfl
      · exact .inl rfl
      · have hreq : r = R₀.top := Prod.ext
          (Set.eq_of_mem_uIcc_of_mem_uIcc' hx ⟨hcu.xLo_le, hcu.le_xHi⟩)
          (le_antisymm hr0.le_tHi hcu.le_tHi)
        exact (hr (hreq ▸ huX)).elim
  · refine ⟨Rect.contains_bot ⟨h1, h2⟩, .inl rfl, ?_, hint, ⟨⟨h1, h2⟩,
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu0.top_mem, fun u hu hcu => ?_⟩⟩
    · rintro p (rfl | rfl)
      · exact .inr rfl
      · exact .inl (.inr rfl)
    · rcases Finset.mem_insert.mp hu with rfl | huX
      · exact .inl rfl
      rcases hu0.only_corners u huX (hsub u hcu) with rfl | rfl
      · have hreq : r = R₀.bot := Prod.ext
          (Set.eq_of_mem_uIcc_of_mem_uIcc hx ⟨hcu.xLo_le, hcu.le_xHi⟩)
          (le_antisymm hcu.tLo_le hr0.tLo_le)
        exact (hr (hreq ▸ huX)).elim
      · exact .inr rfl

/-- Every rectangle in `splitNewRects I r` arises by splitting some hit rectangle `R₀ ∈ I`. -/
private theorem mem_splitNewRects {I : Finset (Rect α β)} {r : α × β} {R : Rect α β}
    (hR : R ∈ splitNewRects I r) :
    ∃ R₀ ∈ I, R₀.Contains r ∧
      ((R = ⟨R₀.bot, r⟩ ∧ R₀.bot.1 ≠ r.1 ∧ R₀.bot.2 < r.2) ∨
        (R = ⟨r, R₀.top⟩ ∧ r.1 ≠ R₀.top.1 ∧ r.2 < R₀.top.2)) := by
  rcases Finset.mem_union.mp hR with hBot | hTop
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hBot
    rcases Finset.mem_union.mp hp with hpSW | hpSE
    · obtain ⟨hpImg, h1, h2⟩ := Finset.mem_filter.mp hpSW
      obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hpImg
      obtain ⟨h0, hr0, _⟩ := Finset.mem_filter.mp hR₀
      exact ⟨R₀, h0, hr0, .inl ⟨rfl, h1.ne, h2⟩⟩
    · obtain ⟨hpImg, h1, h2⟩ := Finset.mem_filter.mp hpSE
      obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hpImg
      obtain ⟨h0, hr0, _⟩ := Finset.mem_filter.mp hR₀
      exact ⟨R₀, h0, hr0, .inl ⟨rfl, h1.ne', h2⟩⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hTop
    rcases Finset.mem_union.mp hq with hqNE | hqNW
    · obtain ⟨hqImg, h1, h2⟩ := Finset.mem_filter.mp hqNE
      obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hqImg
      obtain ⟨h0, hr0, _⟩ := Finset.mem_filter.mp hR₀
      exact ⟨R₀, h0, hr0, .inr ⟨rfl, h1.ne, h2⟩⟩
    · obtain ⟨hqImg, h1, h2⟩ := Finset.mem_filter.mp hqNW
      obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hqImg
      obtain ⟨h0, hr0, _⟩ := Finset.mem_filter.mp hR₀
      exact ⟨R₀, h0, hr0, .inr ⟨rfl, h1.ne', h2⟩⟩

/-- Replacing hit rectangles `S = {R ∈ I | R.Contains r}` by `splitNewRects I r` preserves
`IndependentRects` upon inserting `r ∉ X`. -/
private theorem independentRects_split {X : Finset (α × β)} {I : Finset (Rect α β)}
    (hI : IndependentRects X I) {r : α × β} (hrX : r ∉ X) :
    IndependentRects (Insert.insert r X) ((I \ I.filter (·.Contains r)) ∪ splitNewRects I r) := by
  let S := I.filter fun R => R.Contains r
  have hold : ∀ R ∈ I \ S, R ∈ I ∧ ¬ R.Contains r := fun R hR => by
    simp only [S, Finset.mem_sdiff, Finset.mem_filter, not_and] at hR
    exact ⟨hR.1, hR.2 hR.1⟩
  refine ⟨fun R hR => ?_, fun R₁ hR₁ R₂ hR₂ hne => ?_⟩
  · -- Unsatisfiability in `insert r X`: old rectangles miss `r`; new ones come from `split_rect`.
    rcases Finset.mem_union.mp hR with hR | hR
    · obtain ⟨hRI, hRr⟩ := hold R hR
      have hu := hI.unsatisfied R hRI
      refine ⟨hu.valid, Finset.mem_insert_of_mem hu.bot_mem, Finset.mem_insert_of_mem hu.top_mem,
        fun u hu' hc => ?_⟩
      rcases Finset.mem_insert.mp hu' with rfl | huX
      · exact (hRr hc).elim
      · exact hu.only_corners u huX hc
    · obtain ⟨R₀, h0, hr0, hR'⟩ := mem_splitNewRects hR
      exact (split_rect hI h0 hrX hr0 hR').unsatisfied
  · -- Corner independence across all four old/new pairs.
    rw [Rect.hasCornerInInterior_iff]
    rintro ⟨p, q, hp, hq, hin⟩
    rcases Finset.mem_union.mp hR₁ with h1 | h1 <;> rcases Finset.mem_union.mp hR₂ with h2 | h2
    · exact hI.noCornerInInterior R₁ (hold R₁ h1).1 R₂ (hold R₂ h2).1 hne
        (Rect.hasCornerInInterior_iff.2 ⟨p, q, hp, hq, hin⟩)
    · -- `R₁` old, `R₂` new inside `R₀ ∈ S`: the corner of `R₁` lies inside `R₀`.
      obtain ⟨R₀, h0, hr0, hR'⟩ := mem_splitNewRects h2
      obtain ⟨h1I, h1r⟩ := hold R₁ h1
      exact hI.noCornerInInterior R₁ h1I R₀ h0 (fun h => h1r (h ▸ hr0))
        (Rect.hasCornerInInterior_iff.2
          ⟨p, q, hp, hq, (split_rect hI h0 hrX hr0 hR').interior_subset _ hin⟩)
    · -- `R₁` new from `R₀ ∋ r`, `R₂` old with `r ∉ R₂`: the corner lies on the grid of `R₀, r`.
      obtain ⟨R₀, h0, hr0, hR'⟩ := mem_splitNewRects h1
      obtain ⟨h2I, h2r⟩ := hold R₂ h2
      have hsp := split_rect hI h0 hrX hr0 hR'
      exact not_grid_inInterior hI h0 h2I hr0 h2r (hsp.corners_on_grid p hp)
        (hsp.corners_on_grid q hq) hin
    · -- Both new: `r` is a point-corner of both, so any corner of `R₁` inside `R₂` avoids the
      -- axes through `r`, hence must be a point-corner of `R₁` in `insert r X`.
      obtain ⟨R₀, h0, hr0, hR'⟩ := mem_splitNewRects h1
      have hsp1 := split_rect hI h0 hrX hr0 hR'
      obtain ⟨R₀', h0', hr0', hR''⟩ := mem_splitNewRects h2
      have hsp2 := split_rect hI h0' hrX hr0' hR''
      by_cases hpq : p = q
      · subst hpq
        have hp_mem : p ∈ Insert.insert r X :=
          hp.elim (· ▸ hsp1.unsatisfied.bot_mem) (· ▸ hsp1.unsatisfied.top_mem)
        exact Rect.not_inInterior_of_unsat hsp2.unsatisfied hp_mem hin
      obtain ⟨hx, ht⟩ := hin.ne_of_corner hsp2.r_is_corner
      have hpr_or_qr : p = r ∨ q = r := by
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
          rcases hsp1.r_is_corner with h | h <;>
          first | exact absurd rfl hpq | exact .inl h.symm | exact .inr h.symm
      rcases hpr_or_qr with h | h
      · exact hx (by simp [h])
      · exact ht (by simp [h])

/-- Exact cardinality of `splitNewRects I r`: the four quadrant families are pairwise disjoint. -/
private theorem card_splitNewRects (I : Finset (Rect α β)) (r : α × β) :
    (splitNewRects I r).card =
      (upRightSW I r).card + (upLeftSE I r).card +
        ((upRightNE I r).card + (upLeftNW I r).card) := by
  have hdPL : Disjoint (upRightSW I r) (upLeftSE I r) := Finset.disjoint_left.mpr fun _ h h' =>
    lt_asymm (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h').2.1
  have hdPR : Disjoint (upRightNE I r) (upLeftNW I r) := Finset.disjoint_left.mpr fun _ h h' =>
    lt_asymm (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h').2.1
  have hdN : Disjoint ((upRightSW I r ∪ upLeftSE I r).image fun p => Rect.mk p r)
      ((upRightNE I r ∪ upLeftNW I r).image fun q => Rect.mk r q) :=
    Finset.disjoint_left.mpr fun _ h h' => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_, _, hq⟩ := Finset.mem_image.mp h'
      have hp2 : p.2 < r.2 := by
        rcases Finset.mem_union.mp hp with hp | hp
        · exact (Finset.mem_filter.mp hp).2.2
        · exact (Finset.mem_filter.mp hp).2.2
      exact hp2.ne (congrArg (fun R : Rect α β => R.bot.2) hq).symm
  unfold splitNewRects
  rw [Finset.card_union_of_disjoint hdN,
    Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.bot h,
    Finset.card_image_of_injective _ fun _ _ h => congrArg Rect.top h,
    Finset.card_union_of_disjoint hdPL, Finset.card_union_of_disjoint hdPR]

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
    -- Base case `E ⊆ X`: arboral satisfaction refutes any unsatisfied rectangle in `I`.
    have hEX : E ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    suffices I = ∅ by simp [this]
    refine Finset.eq_empty_of_forall_notMem fun R hRI => ?_
    have hu := hI.unsatisfied R hRI
    obtain ⟨u, huE, hbox, hub, hut⟩ := hE R.bot (hsub hu.bot_mem) R.top (hsub hu.top_mem)
      hu.valid.x_ne hu.valid.t_lt.ne
    have hcont : R.Contains u :=
      ⟨hbox.xLo_le, hbox.le_xHi, (min_eq_left hu.valid.t_lt.le).symm.trans_le hbox.yLo_le,
        hbox.le_yHi.trans (max_eq_right hu.valid.t_lt.le).le⟩
    rcases hu.only_corners u (hEX huE) hcont with rfl | rfl
    · exact hub rfl
    · exact hut rfl
  | succ n ih =>
    -- Inductive step: pick `r ∈ E \ X`, split hit rectangles at `r`, and charge the loss (`≤ 12`).
    obtain ⟨r, hrEX⟩ : (E \ X).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hrE, hrX⟩ := Finset.mem_sdiff.mp hrEX
    let X' := Insert.insert r X
    have hn' : (E \ X').card = n := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hrEX, hn, Nat.add_sub_cancel]
    set S := I.filter fun R => R.Contains r
    let N := splitNewRects I r
    have hI' : IndependentRects X' ((I \ S) ∪ N) := independentRects_split hI hrX
    have hS_sub : S ⊆ upRightHit I r ∪ upLeftHit I r := fun R hRS => by
      obtain ⟨hRI, hRr⟩ := Finset.mem_filter.mp hRS
      rcases lt_or_gt_of_ne (hI.unsatisfied R hRI).valid.x_ne with h | h <;>
        simp [upRightHit, upLeftHit, hRI, hRr, h]
    have hS_le : S.card ≤ (upRightSW I r).card + (upRightNE I r).card +
        (upLeftSE I r).card + (upLeftNW I r).card + 12 := by
      have h1 := card_upRight_hit_le hI hrX
      have h2 := card_upLeft_hit_le hI hrX
      exact (Finset.card_le_card hS_sub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hdisj_old : Disjoint (I \ S) N := Finset.disjoint_left.mpr fun R hOld hNew => by
      obtain ⟨hRI, hnot⟩ := Finset.mem_sdiff.mp hOld
      obtain ⟨R₀, h0, hr0, hR'⟩ := mem_splitNewRects hNew
      exact hnot (Finset.mem_filter.mpr ⟨hRI, (split_rect hI h0 hrX hr0 hR').contains_r⟩)
    have hI'_le : ((I \ S) ∪ N).card ≤ 12 * n := ih (Finset.insert_subset hrE hsub) hI' hn'
    rw [Finset.card_union_of_disjoint hdisj_old, card_splitNewRects] at hI'_le
    calc I.card
        = (I \ S).card + S.card :=
          (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I)).symm
      _ ≤ (I \ S).card + ((upRightSW I r).card + (upRightNE I r).card +
            (upLeftSE I r).card + (upLeftNW I r).card + 12) :=
          Nat.add_le_add_left hS_le _
      _ ≤ 12 * n + 12 := by omega
      _ = 12 * (n + 1) := (Nat.mul_succ 12 n).symm

end Splitting

end Cslib.DataStructure.SplayTree
