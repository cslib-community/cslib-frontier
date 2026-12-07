/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module

-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-!
# The extremal layer of the row-column DNF

Let `R` accept Boolean matrices with an all-one row or column. A matrix that falsifies `R` has
a zero in each row and column. Its maximum possible weight is `n * n - n`, and the zero
positions of matrices attaining that weight are precisely the graphs of permutations.

## Main results

* `weight_le_of_rowColumnDNF_eq_false`: the upper bound on the number of ones in a falsifying matrix.
* `rowColumnExtremal_eq_true_iff`: permutation characterization of the extremal assignments.
* `sum_rowColumnExtremal_eq_permanent`: the sum of zero-coordinate monomials on the extremal
  layer is the permanent, with weights in any commutative semiring.

## References

* [T. van Bremen and Y. Pote, *DNFs and d-Ds are Superpolynomially Separated*]
  [vanBremenPote2026], arXiv:2612.05167v1, §2, the layer definition between Claims 1 and 2 and
  the permanent identity after Claim 2. The circuit transformations and size bounds are
  tracked in #11479.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset

variable {ι : Type*} [Fintype ι]

/-- The row-column DNF accepts a Boolean matrix with an all-one row or column. -/
@[expose] def rowColumnDNF (x : ι × ι → Bool) : Bool :=
  decide ((∃ i, ∀ j, x (i, j) = true) ∨ (∃ j, ∀ i, x (i, j) = true))

/-- The complement of the row-column DNF restricted to weight `n * n - n`. -/
@[expose] def rowColumnExtremal (x : ι × ι → Bool) : Bool :=
  !rowColumnDNF x && decide (BitString.weight x = Fintype.card (ι × ι) - Fintype.card ι)

/-- A matrix falsifies the row-column DNF exactly when every row and column contains a zero. -/
theorem rowColumnDNF_eq_false_iff (x : ι × ι → Bool) :
    rowColumnDNF x = false ↔
      (∀ i, ∃ j, x (i, j) = false) ∧ (∀ j, ∃ i, x (i, j) = false) := by
  classical
  simp [rowColumnDNF, not_or, not_exists, not_forall, Bool.not_eq_true]

private def zeroSupport (x : ι × ι → Bool) : Finset (ι × ι) :=
  univ.filter (fun p => x p = false)

@[simp] private theorem mem_zeroSupport (x : ι × ι → Bool) (p : ι × ι) :
    p ∈ zeroSupport x ↔ x p = false := by
  simp [zeroSupport]

private theorem card_zeroSupport (x : ι × ι → Bool) :
    (zeroSupport x).card = Fintype.card (ι × ι) - BitString.weight x :=
  BitString.card_filter_eq_false_eq_card_sub_weight x

/-- Every falsifying matrix has at most `n * n - n` one entries. -/
theorem weight_le_of_rowColumnDNF_eq_false {x : ι × ι → Bool}
    (hx : rowColumnDNF x = false) :
    BitString.weight x ≤ Fintype.card (ι × ι) - Fintype.card ι := by
  classical
  have hr := ((rowColumnDNF_eq_false_iff x).mp hx).1
  have hs : Fintype.card ι ≤ (zeroSupport x).card := by
    simpa using Fintype.card_le_of_surjective (fun p : ↥(zeroSupport x) => p.val.1)
      (fun i => by
        obtain ⟨j, hj⟩ := hr i
        exact ⟨⟨(i, j), (mem_zeroSupport x (i, j)).2 hj⟩, rfl⟩)
  rw [card_zeroSupport] at hs
  have htotal := BitString.weight_le x
  lia

private theorem zeroSupport_eq_permGraph_iff {ι : Type*} [Fintype ι]
    (s : Finset (ι × ι)) (hs : s.card = Fintype.card ι) :
    (∃ π : Equiv.Perm ι, ∀ i j, (i, j) ∈ s ↔ π i = j) ↔
      (∀ i, ∃ j, (i, j) ∈ s) ∧ (∀ j, ∃ i, (i, j) ∈ s) := by
  classical
  constructor
  · rintro ⟨π, h⟩
    exact ⟨fun i => ⟨π i, (h _ _).2 rfl⟩,
      fun j => ⟨π.symm j, (h _ _).2 (π.apply_symm_apply j)⟩⟩
  · rintro ⟨hr, hc⟩
    have card : Fintype.card ↥s = Fintype.card ι := by simpa using hs
    let row : ↥s → ι := fun a => a.val.1
    let col : ↥s → ι := fun a => a.val.2
    have br : Function.Bijective row := (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun i => by obtain ⟨j, h⟩ := hr i; exact ⟨⟨(i, j), h⟩, rfl⟩, card⟩
    have bc : Function.Bijective col := (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun j => by obtain ⟨i, h⟩ := hc j; exact ⟨⟨(i, j), h⟩, rfl⟩, card⟩
    let r := Equiv.ofBijective row br
    let c := Equiv.ofBijective col bc
    refine ⟨r.symm.trans c, fun i j => ?_⟩
    constructor
    · intro h
      let a : ↥s := ⟨(i, j), h⟩
      change c (r.symm (r a)) = j
      rw [r.symm_apply_apply]
      rfl
    · intro h
      have ha := (r.symm i).property
      have he : (r.symm i).val = (i, j) :=
        Prod.ext (r.apply_symm_apply i) h
      rwa [he] at ha

private def permEmbedding (π : Equiv.Perm ι) : ι ↪ (ι × ι) :=
  ⟨fun i => (i, π i), fun _ _ h => congrArg Prod.fst h⟩

private def permGraph (π : Equiv.Perm ι) : Finset (ι × ι) :=
  univ.map (permEmbedding π)

@[simp] private theorem mem_permGraph (π : Equiv.Perm ι) (i j : ι) :
    (i, j) ∈ permGraph π ↔ π i = j := by
  simp [permGraph, permEmbedding]

/-- An extremal assignment has zero entries precisely at the positions of a permutation. -/
theorem rowColumnExtremal_eq_true_iff (x : ι × ι → Bool) :
    rowColumnExtremal x = true ↔
      ∃ π : Equiv.Perm ι, ∀ i j, x (i, j) = false ↔ π i = j := by
  classical
  simp only [rowColumnExtremal, Bool.and_eq_true, Bool.not_eq_true_eq_eq_false,
    decide_eq_true_eq]
  rw [rowColumnDNF_eq_false_iff]
  have hn : Fintype.card ι ≤ Fintype.card (ι × ι) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_self _
  constructor
  · rintro ⟨hrowscols, hw⟩
    have hs : (zeroSupport x).card = Fintype.card ι := by
      rw [card_zeroSupport, hw, Nat.sub_sub_self hn]
    simpa only [mem_zeroSupport] using
      (zeroSupport_eq_permGraph_iff (zeroSupport x) hs).mpr
        (by simpa only [mem_zeroSupport] using hrowscols)
  · rintro ⟨π, hπ⟩
    have hgraph : zeroSupport x = permGraph π := by
      ext ⟨i, j⟩
      simpa only [mem_zeroSupport, mem_permGraph] using hπ i j
    have hcard : (zeroSupport x).card = Fintype.card ι := by
      rw [hgraph, permGraph, card_map, card_univ]
    refine ⟨?_, ?_⟩
    · simpa only [mem_zeroSupport] using
        (zeroSupport_eq_permGraph_iff (zeroSupport x) hcard).mp
          ⟨π, by simpa only [mem_zeroSupport] using hπ⟩
    · rw [card_zeroSupport] at hcard
      have hwle := BitString.weight_le x
      lia

private def permAssignment [DecidableEq ι] (π : Equiv.Perm ι) (p : ι × ι) : Bool :=
  decide (π p.1 ≠ p.2)

@[simp] private theorem permAssignment_eq_false [DecidableEq ι] (π : Equiv.Perm ι) (i j : ι) :
    permAssignment π (i, j) = false ↔ π i = j := by
  simp [permAssignment]

/-- The sum of zero-coordinate monomials over assignments on the extremal layer equals the
permanent. Taking the weights to be individual polynomial variables gives the polynomial
identity after Claim 2 of [vanBremenPote2026, §2]. -/
theorem sum_rowColumnExtremal_eq_permanent {R : Type*} [CommSemiring R] [DecidableEq ι]
    (w : Matrix ι ι R) :
    (∑ x ∈ univ.filter (fun x : ι × ι → Bool => rowColumnExtremal x = true),
      ∏ p ∈ univ.filter (fun p => x p = false), w p.1 p.2) = w.permanent := by
  classical
  rw [← Matrix.permanent_transpose w, Matrix.permanent]
  symm
  apply Finset.sum_bij (fun π _ => permAssignment π)
  · intro π _
    exact mem_filter.mpr ⟨mem_univ _, (rowColumnExtremal_eq_true_iff _).2
      ⟨π, permAssignment_eq_false π⟩⟩
  · intro π _ σ _ h
    ext i
    apply (permAssignment_eq_false π i (σ i)).1
    rw [h]
    exact (permAssignment_eq_false σ i (σ i)).2 rfl
  · intro x hx
    obtain ⟨π, hπ⟩ := (rowColumnExtremal_eq_true_iff _).1 (mem_filter.mp hx).2
    refine ⟨π, mem_univ _, funext ?_⟩
    rintro ⟨i, j⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.not_eq_false] using
      not_congr ((permAssignment_eq_false π i j).trans (hπ i j).symm)
  · intro π _
    change (∏ i, w i (π i)) = ∏ p ∈ zeroSupport (permAssignment π), w p.1 p.2
    have hgraph : zeroSupport (permAssignment π) = permGraph π := by
      ext ⟨i, j⟩
      simp
    rw [hgraph, permGraph, Finset.prod_map] <;> rfl

end Cslib.Circuits.Boolean
