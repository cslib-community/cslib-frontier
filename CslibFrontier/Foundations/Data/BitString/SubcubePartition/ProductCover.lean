/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.SubcubePartition.Cover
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
-/

namespace Cslib.BitString.SubcubePartition

open Finset PartialAssignment

variable {ι I : Type*}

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
public theorem exists_minimalCover_two_blocks (r s : ℕ) :
    ∃ P : Finset (PartialAssignment (Fin (2 * r ^ 2 + s))), IsMinimalCover P ∧
      pointCount P = (2 ^ (r ^ 2) - ∑ i ∈ range r, 2 ^ (r * i + 1)) ^ 2 * 2 ^ s ∧
      P.card = pointCount P + 2 * r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨P, hp, hc, hpt, _⟩ :=
      exists_of_disjoint (ι := Fin (2 * 0 ^ 2 + s)) (I := Empty) Empty.elim (fun i => i.elim)
    have hpc := hpt (fun i => i.elim)
    exact ⟨P, hp.isMinimalCover, by simpa [hpc] using hc, by simpa using hpc⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · let i₀ : Fin (2 * 1 ^ 2 + s) := ⟨0, by omega⟩
    let f (b : Bool) : PartialAssignment (Fin (2 * 1 ^ 2 + s)) := Function.update empty i₀ (some b)
    have hf : Function.Injective f := fun _ _ h => by simpa [f] using congrFun h i₀
    have ha (b) (x) : (f b).Agrees x ↔ x i₀ = b := by simp [f, Agrees, Function.update_apply]
    have hp : IsPartition (univ.map ⟨f, hf⟩) := fun x =>
      ⟨f (x i₀), ⟨mem_map_of_mem _ (mem_univ _), (ha _ _).mpr rfl⟩, fun ρ ⟨hρ, hx⟩ => by
        obtain ⟨b, _, rfl⟩ := mem_map.mp hρ
        exact congrArg f ((ha b x).mp hx).symm⟩
    have hn (b) : (f b).free.Nonempty := ⟨⟨1, by omega⟩, by simp [f, i₀]⟩
    have hpt : pointCount (univ.map ⟨f, hf⟩) = 0 := by simp [pointCount, hn]
    exact ⟨univ.map ⟨f, hf⟩, hp.isMinimalCover, by simpa using hpt,
      by simp only [hpt, card_map, card_univ, Fintype.card_bool, zero_add, mul_one]⟩
  have hr : 2 ≤ r := by omega
  let k (i : Fin r) : Fin (r ^ 2) := ⟨r * i.val + 1, by
    have h := Nat.mul_le_mul_left r (Nat.succ_le_of_lt i.isLt)
    rw [pow_two, Nat.mul_succ] at *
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
