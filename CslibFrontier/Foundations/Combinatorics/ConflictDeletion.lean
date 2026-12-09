/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith

/-!
# Finite colouring and conflict deletion

Partitioning virtual rows into `q` colour classes places each marker in one class, and each
loop-free conflict survives in a single class with frequency `1/q`. This module proves the finite
averaging estimate allowing parallel conflicts on the same row pair.

## Main definitions

* `Cslib.ConflictDeletion.markersInColour`, `Cslib.ConflictDeletion.conflictsInColour`,
  `Cslib.ConflictDeletion.conflictSurvivors`: colour-class markers, monochromatic conflicts, and
  markers remaining after conflict deletion.

## Main results

* `Cslib.ConflictDeletion.card_markers_le_of_conflict_bound`: deterministic marker count bound from
  per-class survivor bounds and a linear conflict budget.
-/

public section

namespace Cslib.ConflictDeletion

private def monochromaticConflictCount {R I : Type*} [Fintype I]
    (edge : I → R × R) {q : ℕ} (colour : R → Fin q) : ℕ :=
  ∑ i, if colour (edge i).1 = colour (edge i).2 then 1 else 0

private theorem mul_sum_same_colour_eq_card {R : Type*} [Fintype R] [DecidableEq R]
    (q : ℕ) {a b : R} (hab : a ≠ b) :
    q * (∑ colour : R → Fin q, if colour a = colour b then 1 else 0) =
      Fintype.card (R → Fin q) := by
  classical
  let e := Equiv.funSplitAt a (Fin q)
  let B := {z : R // z ≠ a} → Fin q
  let f : Fin q × B → ℕ := fun v => if v.1 = v.2 ⟨b, Ne.symm hab⟩ then 1 else 0
  have hsum : (∑ colour : R → Fin q, if colour a = colour b then 1 else 0) =
      Fintype.card B := by
    calc
      _ = ∑ v : Fin q × B, f v := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ g : B, ∑ c : Fin q, if c = g ⟨b, Ne.symm hab⟩ then 1 else 0 :=
        Fintype.sum_prod_type_right f
      _ = Fintype.card B := by simp
  rw [hsum]
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard.symm

private theorem exists_colour_mul_monochromatic_le {R I : Type*}
    [Finite R] [Fintype I] (edge : I → R × R)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2) {q : ℕ} (hq : 0 < q) :
    ∃ colour : R → Fin q,
      q * monochromaticConflictCount edge colour ≤ Fintype.card I := by
  classical
  have := Fintype.ofFinite R
  let defaultColour : R → Fin q := fun _ => ⟨0, hq⟩
  have hnonempty : (Finset.univ : Finset (R → Fin q)).Nonempty :=
    ⟨defaultColour, Finset.mem_univ _⟩
  have htotal :
      (∑ colour : R → Fin q, q * monochromaticConflictCount edge colour) =
        ∑ _colour : R → Fin q, Fintype.card I := by
    rw [show (∑ colour : R → Fin q, q * monochromaticConflictCount edge colour) =
        ∑ i : I, q * ∑ colour : R → Fin q, if colour (edge i).1 = colour (edge i).2 then 1 else 0
        by sum_ring [monochromaticConflictCount]]
    sum_ring [fun i => mul_sum_same_colour_eq_card q (hloop i)]
  obtain ⟨colour, _, hcolour⟩ := Finset.exists_le_of_sum_le hnonempty htotal.le
  exact ⟨colour, hcolour⟩

/-- Markers assigned to one colour by the colour of their virtual row. -/
@[expose] def markersInColour {R M : Type*} [Fintype M] (row : M → R)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset M :=
  Finset.univ.filter fun m => colour (row m) = c

/-- Conflicts with both endpoint rows in one colour class. -/
@[expose] def conflictsInColour {R I : Type*} [Fintype I] (edge : I → R × R)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset I :=
  Finset.univ.filter fun i => colour (edge i).1 = c ∧ colour (edge i).2 = c

/-- Delete a designated marker for every conflict retained in a colour class. Several conflicts may
designate the same marker. -/
@[expose] def conflictSurvivors {R M I : Type*} [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset M :=
  markersInColour row colour c \ (conflictsInColour edge colour c).image head

private theorem sum_card_markersInColour {R M : Type*} [Fintype M]
    (row : M → R) {q : ℕ} (colour : R → Fin q) :
    (∑ c, (markersInColour row colour c).card) = Fintype.card M := by
  classical
    simpa only [markersInColour, Function.comp_apply, Finset.mem_univ, Finset.filter_true,
      Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset M) (Finset.univ : Finset (Fin q)) (colour ∘ row)

private theorem sum_card_conflictsInColour {R I : Type*} [Fintype I]
    (edge : I → R × R) {q : ℕ} (colour : R → Fin q) :
    (∑ c, (conflictsInColour edge colour c).card) =
      monochromaticConflictCount edge colour := by
  classical
  simp only [conflictsInColour, Finset.card_eq_sum_ones, Finset.sum_filter,
    monochromaticConflictCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases heq : colour (edge i).1 = colour (edge i).2
  · simp [heq]
  · have hne : ∀ c, ¬ (colour (edge i).1 = c ∧ colour (edge i).2 = c) := fun c h =>
      heq (h.1.trans h.2.symm)
    simp [hne, heq]

private theorem card_le_of_colour_class_deletions {R M I : Type*}
    [Fintype R] [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    {q : ℕ} (colour : R → Fin q) (A B : ℕ)
    (hbound : ∀ c, (conflictSurvivors row edge head colour c).card ≤
      A * (markersInColour (fun r : R => r) colour c).card + B) :
    Fintype.card M ≤ A * Fintype.card R + q * B +
      monochromaticConflictCount edge colour := by
  classical
  have hclass : ∀ c, (markersInColour row colour c).card ≤
      A * (markersInColour (fun r : R => r) colour c).card + B +
        (conflictsInColour edge colour c).card := by
    intro c
    have hcover := Finset.card_le_card_sdiff_add_card
      (s := markersInColour row colour c)
      (t := (conflictsInColour edge colour c).image head)
    have hdelete := Finset.card_image_le (s := conflictsInColour edge colour c) (f := head)
    have hsurvive := hbound c
    change (markersInColour row colour c).card ≤
      (conflictSurvivors row edge head colour c).card +
        ((conflictsInColour edge colour c).image head).card at hcover
    omega
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin q))) => hclass c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    sum_card_markersInColour, sum_card_conflictsInColour] at hsum
  exact hsum

/-- Deterministic marker estimate: when on average at most `q` conflicts occur per virtual row
(`Fintype.card I ≤ q * Fintype.card R`) and every conflict-deleted colour class obeys a matrix
bound, all markers obey the displayed bound. -/
theorem card_markers_le_of_conflict_bound {R M I : Type*}
    [Fintype R] [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2)
    {q : ℕ} (hq : 0 < q) (hconflicts : Fintype.card I ≤ q * Fintype.card R)
    (A B : ℕ)
    (hbound : ∀ (colour : R → Fin q) c,
      (conflictSurvivors row edge head colour c).card ≤
        A * (markersInColour (fun r : R => r) colour c).card + B) :
    Fintype.card M ≤ (A + 1) * Fintype.card R + q * B := by
  classical
  obtain ⟨colour, hcolour⟩ := exists_colour_mul_monochromatic_le edge hloop hq
  have hsmall : monochromaticConflictCount edge colour ≤ Fintype.card R :=
    Nat.le_of_mul_le_mul_left (hcolour.trans hconflicts) hq
  have h := card_le_of_colour_class_deletions row edge head colour A B (hbound colour)
  nlinarith

end Cslib.ConflictDeletion
