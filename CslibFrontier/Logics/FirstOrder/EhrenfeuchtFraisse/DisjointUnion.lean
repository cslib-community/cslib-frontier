/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.EhrenfeuchtFraisse.Basic

/-!
# Ehrenfeucht–Fraïssé games on disjoint unions

If Duplicator wins the `n`-round game on `A₁, B₁` and on `A₂, B₂`, then she wins it on the disjoint
unions of `A₁, A₂` and of `B₁, B₂` (`DuplicatorWins.disjointUnion`). She answers each move in the
part where Spoiler played, with her strategy for that part. No relation holds of a tuple that meets
both parts, so the combined position stays a partial isomorphism.

`IsDisjointUnion i₁ i₂` says that `A` is the disjoint union of the images of two embeddings
`i₁ : A₁ ↪[L] A` and `i₂ : A₂ ↪[L] A`. This form also covers a structure that splits into two
substructures. A position in `A` is given by positions in the two parts and a map
`σ : Fin k → Fin p ⊕ Fin q`, which says for each pebble of `A` which pebble of which part it is.

## Main definitions

* `Cslib.Logic.FO.IsDisjointUnion`: a structure is the disjoint union of two embedded structures.

## Main results

* `Cslib.Logic.FO.DuplicatorWins.disjointUnion`: **composition of games for disjoint unions**.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], Exercise 3.15, second item.
-/

public section

open FirstOrder Language Structure

namespace Cslib.Logic.FO

variable {L : Language} {A A₁ A₂ B B₁ B₂ : Type*} [L.Structure A] [L.Structure A₁]
  [L.Structure A₂] [L.Structure B] [L.Structure B₁] [L.Structure B₂]
  {i₁ : A₁ ↪[L] A} {i₂ : A₂ ↪[L] A} {j₁ : B₁ ↪[L] B} {j₂ : B₂ ↪[L] B}

/-- `A` is the disjoint union of the images of `i₁` and `i₂`: the images partition `A`, and each
tuple in a relation of `A` lies in one of them. Since `i₁` and `i₂` are embeddings, the nullary
relations have the same value in `A`, `A₁` and `A₂`. If the vocabulary has a constant symbol, no
structure is a disjoint union in this sense. -/
structure IsDisjointUnion (i₁ : A₁ ↪[L] A) (i₂ : A₂ ↪[L] A) : Prop where
  /-- The two images are complementary. -/
  isCompl : IsCompl (Set.range i₁) (Set.range i₂)
  /-- No tuple in a relation meets both images. -/
  forall_mem_range : ∀ {l : ℕ} {R : L.Relations l} {t : Fin l → A}, RelMap R t →
    (∀ j, t j ∈ Set.range i₁) ∨ ∀ j, t j ∈ Set.range i₂

private theorem IsDisjointUnion.ne (hA : IsDisjointUnion i₁ i₂) (x : A₁) (y : A₂) :
    i₁ x ≠ i₂ y := fun h => Set.disjoint_left.1 hA.isCompl.disjoint ⟨x, rfl⟩ ⟨y, h.symm⟩

private theorem relMap_sumElim (hA : IsDisjointUnion i₁ i₂) {p q l : ℕ} {a₁ : Fin p → A₁}
    {b₁ : Fin p → B₁} {a₂ : Fin q → A₂} {b₂ : Fin q → B₂} (h₁ : PartialIso L a₁ b₁)
    (h₂ : PartialIso L a₂ b₂) {σ : Fin l → Fin p ⊕ Fin q} {R : L.Relations l}
    (h : RelMap R (Sum.elim (i₁ ∘ a₁) (i₂ ∘ a₂) ∘ σ)) :
    RelMap R (Sum.elim (j₁ ∘ b₁) (j₂ ∘ b₂) ∘ σ) := by
  rcases hA.forall_mem_range h with h' | h'
  · have (j : Fin l) : ∃ x, σ j = .inl x := by
      obtain ⟨y, hy⟩ := h' j
      rcases hσ : σ j with x | x
      · exact ⟨x, rfl⟩
      · exact (hA.ne y (a₂ x) (by simpa [hσ] using hy)).elim
    choose g hg using this
    obtain rfl : σ = Sum.inl ∘ g := funext hg
    exact (j₁.map_rel R _).2 ((h₁.relMap_iff R g).1 ((i₁.map_rel R _).1 h))
  · have (j : Fin l) : ∃ x, σ j = .inr x := by
      obtain ⟨y, hy⟩ := h' j
      rcases hσ : σ j with x | x
      · exact (hA.ne (a₁ x) y (by simpa [hσ] using hy.symm)).elim
      · exact ⟨x, rfl⟩
    choose g hg using this
    obtain rfl : σ = Sum.inr ∘ g := funext hg
    exact (j₂.map_rel R _).2 ((h₂.relMap_iff R g).1 ((i₂.map_rel R _).1 h))

private theorem partialIso_sumElim (hA : IsDisjointUnion i₁ i₂) (hB : IsDisjointUnion j₁ j₂)
    {p q k : ℕ} {a₁ : Fin p → A₁} {b₁ : Fin p → B₁} {a₂ : Fin q → A₂} {b₂ : Fin q → B₂}
    (h₁ : PartialIso L a₁ b₁) (h₂ : PartialIso L a₂ b₂) (σ : Fin k → Fin p ⊕ Fin q) :
    PartialIso L (Sum.elim (i₁ ∘ a₁) (i₂ ∘ a₂) ∘ σ) (Sum.elim (j₁ ∘ b₁) (j₂ ∘ b₂) ∘ σ) where
  eq_iff i j := by
    simp only [Function.comp_apply]
    rcases σ i with x | x <;> rcases σ j with y | y
    · simpa [i₁.injective.eq_iff, j₁.injective.eq_iff] using h₁.eq_iff x y
    · simp [hA.ne, hB.ne]
    · simp [(hA.ne _ _).symm, (hB.ne _ _).symm]
    · simpa [i₂.injective.eq_iff, j₂.injective.eq_iff] using h₂.eq_iff x y
  relMap_iff _ _ := ⟨relMap_sumElim hA h₁ h₂, relMap_sumElim hB h₁.symm h₂.symm⟩

section Snoc

variable {X X₁ X₂ : Type*} (f₁ : X₁ → X) (f₂ : X₂ → X) {p q k : ℕ} (a₁ : Fin p → X₁)
  (a₂ : Fin q → X₂) (σ : Fin k → Fin p ⊕ Fin q)

private theorem snoc_sumElim_inl (c : X₁) :
    (Fin.snoc (Sum.elim (f₁ ∘ a₁) (f₂ ∘ a₂) ∘ σ) (f₁ c) : Fin (k + 1) → X) =
      Sum.elim (f₁ ∘ (Fin.snoc a₁ c : Fin (p + 1) → X₁)) (f₂ ∘ a₂) ∘
        (Fin.snoc (Sum.map Fin.castSucc id ∘ σ) (.inl (Fin.last p)) : Fin (k + 1) → _) :=
  funext <| Fin.lastCases (by simp) fun i => by rcases h : σ i <;> simp [h]

private theorem snoc_sumElim_inr (c : X₂) :
    (Fin.snoc (Sum.elim (f₁ ∘ a₁) (f₂ ∘ a₂) ∘ σ) (f₂ c) : Fin (k + 1) → X) =
      Sum.elim (f₁ ∘ a₁) (f₂ ∘ (Fin.snoc a₂ c : Fin (q + 1) → X₂)) ∘
        (Fin.snoc (Sum.map id Fin.castSucc ∘ σ) (.inr (Fin.last q)) : Fin (k + 1) → _) :=
  funext <| Fin.lastCases (by simp) fun i => by rcases h : σ i <;> simp [h]

end Snoc

/-- **Composition of Ehrenfeucht–Fraïssé games for disjoint unions**
([Libkin, Exercise 3.15][Libkin2004], second item). Let `A` be the disjoint union of `A₁` and `A₂`,
and `B` that of `B₁` and `B₂`. If Duplicator wins the `n`-round game from `(a₁, b₁)` and from
`(a₂, b₂)`, then she wins it on `A` and `B` from every position whose `i`-th pebbles are the images
of the pebbles that `σ i` names. -/
theorem DuplicatorWins.disjointUnion (hA : IsDisjointUnion i₁ i₂) (hB : IsDisjointUnion j₁ j₂) :
    ∀ {n p q k : ℕ} {a₁ : Fin p → A₁} {b₁ : Fin p → B₁} {a₂ : Fin q → A₂} {b₂ : Fin q → B₂},
      DuplicatorWins L n a₁ b₁ → DuplicatorWins L n a₂ b₂ → ∀ σ : Fin k → Fin p ⊕ Fin q,
      DuplicatorWins L n (Sum.elim (i₁ ∘ a₁) (i₂ ∘ a₂) ∘ σ) (Sum.elim (j₁ ∘ b₁) (j₂ ∘ b₂) ∘ σ)
  | 0, _, _, _, _, _, _, _, h₁, h₂, σ =>
    duplicatorWins_zero.2 (partialIso_sumElim hA hB h₁.partialIso h₂.partialIso σ)
  | n + 1, _, _, _, _, _, _, _, h₁, h₂, σ => by
    refine duplicatorWins_succ.2
      ⟨partialIso_sumElim hA hB h₁.partialIso h₂.partialIso σ, fun c => ?_, fun d => ?_⟩
    · rcases Set.eq_univ_iff_forall.1 hA.isCompl.sup_eq_top c with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · obtain ⟨d, hd⟩ := h₁.forth c
        refine ⟨j₁ d, ?_⟩
        rw [snoc_sumElim_inl, snoc_sumElim_inl]
        exact hd.disjointUnion hA hB (h₂.mono n.le_succ) _
      · obtain ⟨d, hd⟩ := h₂.forth c
        refine ⟨j₂ d, ?_⟩
        rw [snoc_sumElim_inr, snoc_sumElim_inr]
        exact (h₁.mono n.le_succ).disjointUnion hA hB hd _
    · rcases Set.eq_univ_iff_forall.1 hB.isCompl.sup_eq_top d with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · obtain ⟨c, hc⟩ := h₁.back d
        refine ⟨i₁ c, ?_⟩
        rw [snoc_sumElim_inl, snoc_sumElim_inl]
        exact hc.disjointUnion hA hB (h₂.mono n.le_succ) _
      · obtain ⟨c, hc⟩ := h₂.back d
        refine ⟨i₂ c, ?_⟩
        rw [snoc_sumElim_inr, snoc_sumElim_inr]
        exact (h₁.mono n.le_succ).disjointUnion hA hB hc _

end Cslib.Logic.FO
