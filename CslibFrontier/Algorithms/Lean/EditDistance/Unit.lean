/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import Cslib.Foundations.Relation.RelatesInSteps
import CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence

/-!
# Levenshtein distance on words

A `SingleEdit` inserts, deletes, or changes one letter anywhere in the current word.
`isLeast_editDist_unit` identifies the Wagner–Fischer table entry with the minimum length of
a sequence of such edits through arbitrary intermediate words. This is the unit-cost case of
[Wagner and Fischer, §3, Theorem 1, p. 171][WagnerFischer1974].
Each alignment gives a unit-step sequence of the same cost, while the lower bound and metric laws
(`editDist_unit_self`, `editDist_unit_comm`, `editDist_unit_triangle`, `editDist_unit_eq_zero_iff`)
specialize the general-cost results in
`CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence`.
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

open Relation EditScript

variable {α : Type*}

/-- One insertion, deletion, or replacement by a different letter in the current word.
The `cons` constructor skips a common first letter and permits edits at any later position. -/
inductive SingleEdit : List α → List α → Prop where
  /-- Insert a letter at the front. -/
  | ins (b : α) (xs : List α) : SingleEdit xs (b :: xs)
  /-- Delete the front letter. -/
  | del (a : α) (xs : List α) : SingleEdit (a :: xs) xs
  /-- Change the front letter, keeping the tail. -/
  | sub {a b : α} (h : a ≠ b) (xs : List α) : SingleEdit (a :: xs) (b :: xs)
  /-- Perform the edit after a common first letter. -/
  | cons (a : α) {xs ys : List α} (h : SingleEdit xs ys) : SingleEdit (a :: xs) (a :: ys)

theorem SingleEdit.symm {x y : List α} (h : SingleEdit x y) : SingleEdit y x := by
  induction h with
  | ins b xs => exact .del b xs
  | del a xs => exact .ins a xs
  | sub h xs => exact .sub h.symm xs
  | cons a _ ih => exact .cons a ih

variable [DecidableEq α]

/-- Realize any alignment by exactly one edit per charged operation. -/
theorem EditScript.relatesInSteps_unit (s : EditScript α) :
    RelatesInSteps SingleEdit (src s) (tgt s) (cost Costs.unit s) := by
  induction s with
  | nil => simp
  | cons o s ih =>
    have keep (b : α) := ih.map (List.cons b) (fun _ _ h => SingleEdit.cons b h)
    cases o with
    | del a => simpa [EditOp.cost, EditOp.src, EditOp.tgt, Nat.add_comm] using
        RelatesInSteps.head _ _ _ _ (SingleEdit.del a (src s)) ih
    | ins b => simpa [EditOp.cost, EditOp.src, EditOp.tgt, Nat.add_comm] using
        RelatesInSteps.head _ _ _ _ (SingleEdit.ins b (src s)) (keep b)
    | sub a b =>
      by_cases h : a = b
      · subst b
        simpa [EditOp.cost, EditOp.src, EditOp.tgt] using keep a
      · simpa [EditOp.cost, EditOp.src, EditOp.tgt, h, Nat.add_comm] using
          RelatesInSteps.head _ _ _ _ (SingleEdit.sub h (src s)) (keep b)

private theorem singleEdit_weightedEdit {x y : List α} :
    SingleEdit x y → WeightedEdit Costs.unit x y 1
  | .ins b xs => (Costs.unit_ins b : (Costs.unit : Costs α).ins b = 1) ▸ WeightedEdit.ins b xs
  | .del a xs => (Costs.unit_del a : (Costs.unit : Costs α).del a = 1) ▸ WeightedEdit.del a xs
  | @SingleEdit.sub _ a b hne xs =>
    (by simp [hne] : (Costs.unit : Costs α).sub a b = 1) ▸ WeightedEdit.sub a b xs
  | .cons a h => .cons a (singleEdit_weightedEdit h)

private theorem relatesInSteps_editSeq {x y : List α} {n : ℕ}
    (h : RelatesInSteps SingleEdit x y n) : EditSeq Costs.unit x y n := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hstep ih => exact .tail ih (singleEdit_weightedEdit hstep)

/-- The Levenshtein distance from a word to itself is zero. -/
@[simp] theorem editDist_unit_self (x : List α) : editDist Costs.unit x x = 0 :=
  editDist_self_eq_zero Costs.unit Costs.isMetric_unit.sub_self x

/-- The Levenshtein distance is the minimum number of single-letter edits at arbitrary positions
in successive words ([Wagner and Fischer, §3, Theorem 1, p. 171][WagnerFischer1974], unit costs). -/
theorem isLeast_editDist_unit (x y : List α) :
    IsLeast {n | RelatesInSteps SingleEdit x y n} (editDist Costs.unit x y) :=
  ⟨by simpa only [Set.mem_ofPred_eq, src_optScript, tgt_optScript, cost_optScript] using
        (optScript Costs.unit x y).relatesInSteps_unit,
    fun _ hn => (isLeast_editDist_editSeq Costs.unit Costs.isMetric_unit x y).2
      (relatesInSteps_editSeq hn)⟩

/-- Levenshtein distance is symmetric. -/
theorem editDist_unit_comm (x y : List α) : editDist Costs.unit x y = editDist Costs.unit y x :=
  editDist_comm Costs.unit Costs.isSymmetric_unit x y

/-- The triangle inequality for Levenshtein distance. -/
theorem editDist_unit_triangle (x y z : List α) :
    editDist Costs.unit x z ≤ editDist Costs.unit x y + editDist Costs.unit y z :=
  editDist_triangle Costs.unit Costs.isMetric_unit x y z

/-- Two words have Levenshtein distance zero exactly when they agree. -/
@[simp] theorem editDist_unit_eq_zero_iff {x y : List α} : editDist Costs.unit x y = 0 ↔ x = y :=
  editDist_eq_zero_iff Costs.unit Costs.isMetric_unit.sub_self
    (fun _ => by simp) (fun _ => by simp) fun h => by simp [h]

end Cslib.Algorithms.Lean.EditDistance
