/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Reindex
import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Completion
import Mathlib.Order.Interval.Finset.Fin

/-!
# Minimal subcube covers with two blocks of coordinates

Take two blocks of equal size. In each block, forbid disjoint subcubes by prescribing
the position of the highest set bit. The restrictions in one block leave the other block
free, so the two families overlap. Complete the cover by adding every remaining input
as a singleton. A private point for each original cell uses the all-zero word in the
other block.

## Main results

* `exists_minimalCover_two_blocks` constructs a minimal cover with a prescribed square
  times a power of two as its number of singleton cells.
* `IsMinimalCover.reindex` and `pointCount_reindex` transport the construction along an
  equivalence of coordinates.
-/

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι κ I : Type*} {P : Finset (PartialAssignment ι)}

/-- Renaming coordinates preserves minimality of a cover of the entire cube. -/
public theorem IsMinimalCover.reindex (h : IsMinimalCover P) (e : ι ≃ κ) :
    IsMinimalCover (reindex e P) := by
  have agrees (ρ : PartialAssignment κ) (x : κ → Bool) :
      Agrees (ρ ∘ e) (x ∘ e) ↔ ρ.Agrees x := e.forall_congr fun _ => Iff.rfl
  constructor
  · intro x _
    obtain ⟨ρ, hρ, ha⟩ := h.covers (x ∘ e) (agrees_empty _)
    refine ⟨ρ ∘ e.symm, mem_reindex.mpr ?_, (agrees _ _).mp ?_⟩
    · simpa [Function.comp_def] using hρ
    · simpa [Function.comp_def] using ha
  · intro ρ hρ
    obtain ⟨x, _, ha, hu⟩ := h.witness _ (mem_reindex.mp hρ)
    refine ⟨x ∘ e.symm, agrees_empty _, (agrees _ _).mp ?_, fun σ hσ hb => ?_⟩
    · simpa [Function.comp_def] using ha
    · have hs := (agrees _ _).mpr hb
      simp only [Function.comp_def, e.symm_apply_apply] at hs
      have he := hu _ (mem_reindex.mp hσ) hs
      ext1 i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact congrFun he j

/-- Renaming coordinates leaves the number of singleton cells unchanged. -/
@[simp] public theorem pointCount_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (P : Finset (PartialAssignment ι)) :
    pointCount (reindex e P) = pointCount P := by
  rw [pointCount, filter_reindex, card_reindex, pointCount]
  refine congrArg card (filter_congr fun ρ _ => ?_)
  simp only [eq_empty_iff_forall_notMem, mem_free, Function.comp_apply]
  exact e.symm.forall_congr fun _ => Iff.rfl

/-- Complete an indexed family of nonpoint cells with private points by adding the uncovered
inputs as singleton cells. The initial cells may overlap. -/
private theorem complete_private [Fintype ι] [DecidableEq ι] [Fintype I]
    (f : I → PartialAssignment ι) (A : Finset (ι → Bool))
    (ha : ∀ x, x ∈ A ↔ ¬∃ i, (f i).Agrees x)
    (hp : ∀ i, ∃ x, ∀ j, (f j).Agrees x ↔ j = i)
    (hf : ∀ i, (f i).free.Nonempty) :
    ∃ Q : Finset (PartialAssignment ι), IsMinimalCover Q ∧
      pointCount Q = A.card ∧ Q.card = pointCount Q + Fintype.card I := by
  classical
  let g : I ⊕ A → PartialAssignment ι := Sum.elim f (fun x => singletonCell x.val)
  have privatePt (i : I ⊕ A) : ∃ x, ∀ j, (g j).Agrees x ↔ j = i := by
    rcases i with i | a
    · obtain ⟨x, hx⟩ := hp i
      have hn : x ∉ A := fun h => (ha _).mp h ⟨i, (hx i).mpr rfl⟩
      refine ⟨x, ?_⟩
      rintro (j | b)
      · simpa [g] using hx j
      · have hne : x ≠ b.val := fun he => hn (he.symm ▸ b.property)
        simp [g, hne]
    · refine ⟨a.val, ?_⟩
      rintro (j | b)
      · have hn : ¬(f j).Agrees a.val := fun h => (ha _).mp a.property ⟨j, h⟩
        simp [g, hn]
      · simp only [g, Sum.elim_inr, agrees_singletonCell, Sum.inr.injEq]
        exact eq_comm.trans Subtype.ext_iff.symm
  have hg : Function.Injective g := by
    intro i j hij
    obtain ⟨x, hx⟩ := privatePt j
    exact (hx i).mp (hij.symm ▸ (hx j).mpr rfl)
  let Q := univ.map (⟨g, hg⟩ : I ⊕ A ↪ PartialAssignment ι)
  have points : pointCount Q = A.card := by
    have hn (i : I) := (hf i).ne_empty
    simp only [Q, pointCount, filter_map, card_map, card_filter, Fintype.sum_sum_type]
    simp [g, hn]
  refine ⟨Q, ?_, points, by simp [Q, points, add_comm]⟩
  constructor
  · intro x _
    by_cases he : ∃ i, (f i).Agrees x
    · obtain ⟨i, hi⟩ := he
      exact ⟨_, mem_map_of_mem _ (mem_univ (.inl i)), hi⟩
    · let a : A := ⟨x, (ha x).mpr he⟩
      exact ⟨_, mem_map_of_mem _ (mem_univ (.inr a)), agrees_singletonCell.mpr rfl⟩
  · intro ρ hρ
    obtain ⟨i, _, rfl⟩ := mem_map.mp hρ
    obtain ⟨x, hx⟩ := privatePt i
    refine ⟨x, agrees_empty _, (hx i).mpr rfl, fun σ hσ hσx => ?_⟩
    obtain ⟨j, _, rfl⟩ := mem_map.mp hσ
    exact congrArg g ((hx j).mp hσx)

/-- Put the restrictions from one block on the chosen side, leaving the other bits free. -/
private def liftBlock {s : ℕ} (f : I → PartialAssignment ι) (b : Bool × I) :
    PartialAssignment (Bool × ι ⊕ Fin s) :=
  Sum.elim (fun p => if p.1 = b.1 then f b.2 p.2 else none) fun _ => none

private theorem agrees_liftBlock {s : ℕ} (f : I → PartialAssignment ι) (b : Bool × I)
    (x : Bool × ι ⊕ Fin s → Bool) :
    (liftBlock f b).Agrees x ↔ (f b.2).Agrees (fun j => x (.inl (b.1, j))) := by
  refine ⟨fun h j c hc => h (.inl (b.1, j)) c (by simp [liftBlock, hc]), ?_⟩
  rintro h (⟨a, j⟩ | k) c hc
  · by_cases ha : a = b.1
    · subst a
      exact h j c (by simpa [liftBlock] using hc)
    · simp [liftBlock, ha] at hc
  · simp [liftBlock] at hc

/-- The unused words in each block can be chosen independently. -/
private theorem double_block [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype I]
    (s : ℕ) (f : I → PartialAssignment ι)
    (hu : ∀ i j x, (f i).Agrees x → (f j).Agrees x → i = j)
    (hz : ∃ z, ∀ i, ¬ (f i).Agrees z) :
    ∃ Q : Finset (PartialAssignment (Bool × ι ⊕ Fin s)), IsMinimalCover Q ∧
      pointCount Q = (2 ^ Fintype.card ι - ∑ i, 2 ^ (f i).free.card) ^ 2 * 2 ^ s ∧
      Q.card = pointCount Q + 2 * Fintype.card I := by
  classical
  obtain ⟨z, hz⟩ := hz
  let pieces (i : I) := univ.filter (f i).Agrees
  let A := (univ.biUnion pieces)ᶜ
  have ha (x) : x ∈ A ↔ ¬∃ i, (f i).Agrees x := by simp [A, pieces]
  have disj : ((univ : Finset I) : Set I).PairwiseDisjoint pieces :=
    fun i _ j _ hij => disjoint_left.mpr fun x hx hy =>
      hij (hu i j x (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have hcard : A.card = 2 ^ Fintype.card ι - ∑ i, 2 ^ (f i).free.card := by
    rw [card_compl, card_biUnion disj]
    simp [pieces, card_filter_agrees]
  let B := univ.filter fun x : Bool × ι ⊕ Fin s → Bool =>
    ∀ b, (fun i => x (.inl (b, i))) ∈ A
  have hb (x) : x ∈ B ↔ ¬∃ bi, (liftBlock (s := s) f bi).Agrees x := by
    simp [B, ha, agrees_liftBlock, Prod.exists]
  have total : B.card = A.card ^ 2 * 2 ^ s := by
    let e := (Equiv.sumArrowEquivProdArrow (Bool × ι) (Fin s) Bool).trans
      ((Equiv.curry Bool ι Bool).prodCongr (Equiv.refl _))
    calc
      _ = ((Fintype.piFinset fun _ : Bool => A) ×ˢ (univ : Finset (Fin s → Bool))).card := by
        apply card_equiv e
        intro x
        simp only [B, mem_filter, mem_univ, true_and, mem_product, and_true, Fintype.mem_piFinset]
        rfl
      _ = _ := by simp
  have pw (bi : Bool × I) : ∃ x, ∀ aj, (liftBlock (s := s) f aj).Agrees x ↔ aj = bi := by
    obtain ⟨b, i⟩ := bi
    let x := (f i).fill z
    have hx : (f i).Agrees x := (f i).agrees_fill z
    let y : Bool × ι ⊕ Fin s → Bool :=
      Sum.elim (fun p => if p.1 = b then x p.2 else z p.2) fun _ => false
    refine ⟨y, ?_⟩
    rintro ⟨a, j⟩
    rw [agrees_liftBlock]
    by_cases ha : a = b
    · subst a
      have iff : (f j).Agrees x ↔ j = i :=
        ⟨fun h => hu j i _ h hx, by rintro rfl; exact hx⟩
      simpa [y] using iff
    · simp [y, ha, hz]
  have free (bi : Bool × I) : (liftBlock (s := s) f bi).free.Nonempty := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨.inl (!bi.1, j), by simp [liftBlock]⟩
  obtain ⟨Q, hQ, hp, hq⟩ := complete_private _ B hb pw free
  exact ⟨Q, hQ, by rw [hp, total, hcard], by simpa using hq⟩

/-- Forbid one prefix at each of the lengths determined by the marker positions
`r * i + 1` in each of two disjoint blocks. Completing by singletons gives exactly
`2 * r` nonsingleton cells, with any number `s` of extra bits. -/
public theorem exists_minimalCover_two_blocks (r s : ℕ) (hr : 2 ≤ r) :
    ∃ P : Finset (PartialAssignment (Fin (2 * r ^ 2 + s))), IsMinimalCover P ∧
      pointCount P = (2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s ∧
      P.card = pointCount P + 2 * r := by
  let k (i : Fin r) : Fin (r ^ 2) := ⟨r * i.val + 1, by
    have h := Nat.mul_le_mul_left r (show i.val + 1 ≤ r from i.isLt)
    rw [Nat.mul_succ] at h
    rw [pow_two]
    omega⟩
  have hk : StrictMono k :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h (by omega)) _
  let f (i : Fin r) : PartialAssignment (Fin (r ^ 2)) :=
    fun j => if j < k i then none else some (decide (j = k i))
  have ord {i j : Fin r} {x} (h : (f i).Agrees x) (h' : (f j).Agrees x) : k j ≤ k i := by
    by_contra! hij
    have hx := h (k j) false (by simp [f, not_lt_of_ge hij.le, hij.ne'])
    have hx' := h' (k j) true (by simp [f])
    exact Bool.false_ne_true (hx.symm.trans hx')
  have hu : ∀ i j x, (f i).Agrees x → (f j).Agrees x → i = j :=
    fun _ _ _ h h' => hk.injective (le_antisymm (ord h' h) (ord h h'))
  have hz : ∃ z, ∀ i, ¬ (f i).Agrees z :=
    ⟨fun _ => false, fun i h => Bool.false_ne_true (h (k i) true (by simp [f]))⟩
  have hf (i : Fin r) : (f i).free.card = r * i.val + 1 := by
    have he : (f i).free = Iio (k i) := by
      ext j
      by_cases hj : j < k i <;> simp [f, hj]
    rw [he, Fin.card_Iio]
  have : Nonempty (Fin (r ^ 2)) := ⟨k ⟨0, by omega⟩⟩
  obtain ⟨P, hP, hp, hq⟩ := double_block s f hu hz
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Bool × Fin (r ^ 2) ⊕ Fin s) = 2 * r ^ 2 + s by simp)
  refine ⟨reindex e P, hP.reindex e, ?_, ?_⟩
  · rw [pointCount_reindex, hp, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
    simp only [hf]
  · simpa using hq

end Cslib.BitString.SubcubePartition
