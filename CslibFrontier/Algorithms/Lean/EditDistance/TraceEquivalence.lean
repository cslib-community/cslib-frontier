/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic

/-!
# General-cost Wagner–Fischer trace equivalence and metric properties

This module formalizes the general-cost trace equivalence of
[Wagner and Fischer, §2–§3, Theorem 1][WagnerFischer1974], extending
`CslibFrontier.Algorithms.Lean.EditDistance.Unit` from unit costs to arbitrary `ℕ`-valued letter
costs `C : Costs α` satisfying the metric criterion. Compared to [WagnerFischer1974] (which allows
nonnegative real letter costs), costs here take values in `ℕ` as in
`CslibFrontier.Algorithms.Lean.EditDistance.Basic`; combining `isLeast_editDist_editSeq` with
`isLeast_editDist` identifies the minimum edit-sequence cost with the minimum trace (`EditScript`)
cost.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.Costs.IsMetric`: the zero-diagonal and triangle-inequality
  metric criterion on `α ∪ {Λ}` ([WagnerFischer1974], §2, p. 169), stated without requiring
  symmetry or strict positivity.
* `Cslib.Algorithms.Lean.EditDistance.Costs.IsSymmetric`: symmetry of insertion/deletion and
  substitution costs (`del a = ins a` and `sub a b = sub b a`).
* `Cslib.Algorithms.Lean.EditDistance.WeightedEdit`: a single weighted insertion, deletion, or
  replacement at an arbitrary position in a word.
* `Cslib.Algorithms.Lean.EditDistance.EditSeq`: a finite sequence of weighted single-letter edits
  with accumulated cost.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.EditScript.editSeq`: every edit script (trace) yields an
  edit sequence of the exact same cost.
* `Cslib.Algorithms.Lean.EditDistance.isLeast_editDist_editSeq` (**Wagner–Fischer Theorem 1**,
  §3, p. 171): under `C.IsMetric`, `editDist C x y` is the minimum cost of an edit sequence from
  `x` to `y`.
* `Cslib.Algorithms.Lean.EditDistance.editDist_self_eq_zero`,
  `Cslib.Algorithms.Lean.EditDistance.editDist_singleton_singleton`,
  `Cslib.Algorithms.Lean.EditDistance.editDist_triangle`,
  `Cslib.Algorithms.Lean.EditDistance.editDist_comm`,
  `Cslib.Algorithms.Lean.EditDistance.editDist_eq_zero_iff`: reflexivity, single-letter replacement
  cost, triangle inequality, symmetry (under `C.IsSymmetric`), and zero characterization (under
  positive off-diagonal costs).

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

open EditScript

variable {α : Type*}

namespace Costs

/-- Triangle-inequality and zero-diagonal conditions for letter costs `C` on `α ∪ {Λ}`
([WagnerFischer1974], §2, p. 169), stated without requiring symmetry or strict positivity:
keeping a letter is free (`sub a a = 0`) and every two-step replacement via another letter or the
empty word costs at least the direct operation. -/
structure IsMetric (C : Costs α) : Prop where
  /-- Keeping a letter is free. -/
  sub_self (a : α) : C.sub a a = 0
  /-- Replacing `a` by `c` costs at most replacing `a` by `b` and `b` by `c`. -/
  sub_triangle (a b c : α) : C.sub a c ≤ C.sub a b + C.sub b c
  /-- Replacing `a` by `b` costs at most deleting `a` and inserting `b`. -/
  sub_le_del_add_ins (a b : α) : C.sub a b ≤ C.del a + C.ins b
  /-- Deleting `a` costs at most replacing `a` by `b` and deleting `b`. -/
  del_le_sub_add_del (a b : α) : C.del a ≤ C.sub a b + C.del b
  /-- Inserting `b` costs at most inserting `a` and replacing `a` by `b`. -/
  ins_le_ins_add_sub (a b : α) : C.ins b ≤ C.ins a + C.sub a b

/-- Symmetry of letter costs `C`: deleting and inserting the same letter have equal cost, and
substitution cost is symmetric. -/
structure IsSymmetric (C : Costs α) : Prop where
  /-- Deleting `a` costs the same as inserting `a`. -/
  del_eq_ins (a : α) : C.del a = C.ins a
  /-- Replacing `a` by `b` costs the same as replacing `b` by `a`. -/
  sub_comm (a b : α) : C.sub a b = C.sub b a

theorem isMetric_unit [DecidableEq α] : (Costs.unit : Costs α).IsMetric where
  sub_self a := by simp
  sub_triangle a b c := by
    simp only [unit_sub]
    by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all
    split_ifs <;> omega
  sub_le_del_add_ins a b := by simp only [unit_sub, unit_del, unit_ins]; split_ifs <;> omega
  del_le_sub_add_del a b := by simp only [unit_sub, unit_del]; split_ifs <;> omega
  ins_le_ins_add_sub a b := by simp only [unit_sub, unit_ins]; split_ifs <;> omega

theorem isSymmetric_unit [DecidableEq α] : (Costs.unit : Costs α).IsSymmetric where
  del_eq_ins _ := rfl
  sub_comm a b := by simp only [unit_sub, eq_comm]

theorem isMetric_indel [DecidableEq α] : (Costs.indel : Costs α).IsMetric where
  sub_self a := by simp
  sub_triangle a b c := by
    simp only [indel_sub]
    by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all
    split_ifs <;> omega
  sub_le_del_add_ins a b := by simp only [indel_sub, indel_del, indel_ins]; split_ifs <;> omega
  del_le_sub_add_del a b := by simp only [indel_sub, indel_del]; split_ifs <;> omega
  ins_le_ins_add_sub a b := by simp only [indel_sub, indel_ins]; split_ifs <;> omega

theorem isSymmetric_indel [DecidableEq α] : (Costs.indel : Costs α).IsSymmetric where
  del_eq_ins _ := rfl
  sub_comm a b := by simp only [indel_sub, eq_comm]

end Costs

/-- One weighted single-letter insertion, deletion, or replacement at an arbitrary position in a
word ([WagnerFischer1974], §2, p. 169). -/
inductive WeightedEdit (C : Costs α) : List α → List α → ℕ → Prop where
  /-- Insert a letter at the front, incurring `C.ins b`. -/
  | ins (b : α) (xs : List α) : WeightedEdit C xs (b :: xs) (C.ins b)
  /-- Delete the front letter, incurring `C.del a`. -/
  | del (a : α) (xs : List α) : WeightedEdit C (a :: xs) xs (C.del a)
  /-- Replace the front letter `a` by `b`, incurring `C.sub a b`. -/
  | sub (a b : α) (xs : List α) : WeightedEdit C (a :: xs) (b :: xs) (C.sub a b)
  /-- Skip a common first letter and perform the edit in the tail. -/
  | cons (a : α) {xs ys : List α} {w : ℕ} (h : WeightedEdit C xs ys w) :
      WeightedEdit C (a :: xs) (a :: ys) w

/-- Under symmetric letter costs, every weighted edit can be reversed with the same cost. -/
theorem WeightedEdit.symm {C : Costs α} (hC : C.IsSymmetric) {x y : List α} {w : ℕ}
    (h : WeightedEdit C x y w) : WeightedEdit C y x w := by
  induction h with
  | ins b xs => exact hC.del_eq_ins b ▸ .del b xs
  | del a xs => exact hC.del_eq_ins a ▸ .ins a xs
  | sub a b xs => exact hC.sub_comm a b ▸ .sub b a xs
  | cons a _ ih => exact .cons a ih

/-- A finite sequence of weighted single-letter edits transforming `x` into `y` with total cost
`w` ([WagnerFischer1974], §2, p. 169). -/
inductive EditSeq (C : Costs α) : List α → List α → ℕ → Prop where
  /-- Empty edit sequence from a word to itself of cost `0`. -/
  | refl (x : List α) : EditSeq C x x 0
  /-- Append a weighted single-letter edit at the end of a sequence. -/
  | tail {x y z : List α} {w₁ w₂ : ℕ} (h₁ : EditSeq C x y w₁) (h₂ : WeightedEdit C y z w₂) :
      EditSeq C x z (w₁ + w₂)

namespace EditSeq

theorem single {C : Costs α} {x y : List α} {w : ℕ} (h : WeightedEdit C x y w) :
    EditSeq C x y w := by
  simpa only [Nat.zero_add] using EditSeq.tail (.refl x) h

theorem trans {C : Costs α} {x y z : List α} {w₁ w₂ : ℕ}
    (h₁ : EditSeq C x y w₁) (h₂ : EditSeq C y z w₂) : EditSeq C x z (w₁ + w₂) := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hb ih => simpa only [← Nat.add_assoc] using EditSeq.tail ih hb

theorem head {C : Costs α} {x y z : List α} {w₁ w₂ : ℕ}
    (h₁ : WeightedEdit C x y w₁) (h₂ : EditSeq C y z w₂) : EditSeq C x z (w₁ + w₂) :=
  (single h₁).trans h₂

theorem map_cons {C : Costs α} (a : α) {x y : List α} {w : ℕ} (h : EditSeq C x y w) :
    EditSeq C (a :: x) (a :: y) w := by
  induction h with
  | refl => exact .refl _
  | tail _ hb ih => exact .tail ih (.cons a hb)

/-- Under symmetric letter costs, an edit sequence can be reversed with the same cost. -/
theorem symm {C : Costs α} (hC : C.IsSymmetric) {x y : List α} {w : ℕ}
    (h : EditSeq C x y w) : EditSeq C y x w := by
  induction h with
  | refl => exact .refl _
  | tail _ hb ih => simpa only [Nat.add_comm] using head (hb.symm hC) ih

/-- Induction principle bounding `f y` along a weighted edit sequence. -/
theorem apply_le_add {C : Costs α} {x y : List α} {w : ℕ} (h : EditSeq C x y w)
    (f : List α → ℕ) (hstep : ∀ {a b : List α} {c : ℕ}, WeightedEdit C a b c → f b ≤ f a + c) :
    f y ≤ f x + w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hb ih => exact (hstep hb).trans (by omega)

end EditSeq

/-- Realize any edit script (alignment/trace) as a weighted edit sequence of the same cost
([WagnerFischer1974], §3, p. 171). -/
theorem EditScript.editSeq (C : Costs α) (s : EditScript α) :
    EditSeq C s.src s.tgt (s.cost C) := by
  induction s with
  | nil =>
    simp only [src_nil, tgt_nil, cost_nil]
    exact .refl []
  | cons o s ih =>
    have keep (b : α) := ih.map_cons b
    cases o <;>
      simp only [src_cons, tgt_cons, cost_cons, EditOp.src, EditOp.tgt, EditOp.cost,
        List.singleton_append, List.nil_append]
    case del a => exact EditSeq.head (.del a (src s)) ih
    case ins b => exact EditSeq.head (.ins b (src s)) (keep b)
    case sub a b => exact EditSeq.head (.sub a b (src s)) (keep b)

/-- Reversing an edit script swaps deletions and insertions and flips substitutions. -/
private def revScript : EditScript α → EditScript α
  | [] => []
  | .del a :: s => .ins a :: revScript s
  | .ins b :: s => .del b :: revScript s
  | .sub a b :: s => .sub b a :: revScript s

private theorem revScript_spec {C : Costs α} (hC : C.IsSymmetric) (s : EditScript α) :
    (revScript s).src = s.tgt ∧ (revScript s).tgt = s.src ∧ (revScript s).cost C = s.cost C := by
  induction s with
  | nil => simp only [revScript, src_nil, tgt_nil, cost_nil, and_self]
  | cons o s ih =>
    rcases o with a | b | ⟨a, b⟩ <;>
      simp only [revScript, src_cons, tgt_cons, cost_cons, EditOp.src, EditOp.tgt, EditOp.cost,
        ih.1, ih.2.1, ih.2.2]
    · simp only [hC.del_eq_ins, and_self]
    · simp only [hC.del_eq_ins, and_self]
    · simp only [hC.sub_comm, and_self]

/-- Under `sub a a = 0`, the edit distance from any word to itself is zero. -/
theorem editDist_self_eq_zero (C : Costs α) (hsub : ∀ a, C.sub a a = 0) (x : List α) :
    editDist C x x = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    have := editDist_cons_cons_le C a a x x
    rw [hsub a, ih] at this
    omega

/-- Replacing `[a]` by `[b]` costs `C.sub a b` whenever `C.sub a b ≤ C.del a + C.ins b`. -/
theorem editDist_singleton_singleton (C : Costs α) {a b : α}
    (h : C.sub a b ≤ C.del a + C.ins b) :
    editDist C [a] [b] = C.sub a b := by
  rw [editDist_cons_cons, editDist_nil_nil, editDist_nil_left, editDist_nil_right]
  simp only [List.map_singleton, List.sum_singleton]
  omega

-- Fold a single weighted edit at an arbitrary position of `s.tgt` into the alignment `s`,
-- mirroring the unit-cost argument of `Unit.lean` via the metric triangle inequalities.
private theorem dist_le_cost_add {C : Costs α} (hC : C.IsMetric)
    (s : EditScript α) {z : List α} {w : ℕ} (h : WeightedEdit C s.tgt z w) :
    editDist C s.src z ≤ s.cost C + w := by
  induction s generalizing z w with
  | nil =>
    rw [tgt_nil] at h
    cases h with
    | ins b => simp [editDist_nil_cons]
  | cons o s ih =>
    have tailBound := editDist_le_cost C s
    have insert (c : α) := (editDist_cons_right_le C c (src (o :: s)) (tgt (o :: s))).trans
      (Nat.add_le_add_left (editDist_le_cost C (o :: s)) (C.ins c))
    cases o <;> simp only [src_cons, tgt_cons, cost_cons, EditOp.src, EditOp.tgt, EditOp.cost,
      List.singleton_append, List.nil_append] at h insert ⊢
    case del a =>
      exact (editDist_cons_left_le C a (src s) z).trans (by have := ih h; omega)
    case ins b =>
      cases h with
      | ins c => simpa only [Nat.add_comm (C.ins c)] using insert c
      | del => exact tailBound.trans (by omega)
      | sub _ c =>
        exact (editDist_cons_right_le C c (src s) (tgt s)).trans
          (by have := hC.ins_le_ins_add_sub b c; omega)
      | cons _ he =>
        exact (editDist_cons_right_le C b (src s) _).trans (by have := ih he; omega)
    case sub a b =>
      cases h with
      | ins c => simpa only [Nat.add_comm (C.ins c)] using insert c
      | del =>
        exact (editDist_cons_left_le C a (src s) (tgt s)).trans
          (by have := hC.del_le_sub_add_del a b; omega)
      | sub _ c =>
        exact (editDist_cons_cons_le C a c (src s) (tgt s)).trans
          (by have := hC.sub_triangle a b c; omega)
      | cons _ he =>
        exact (editDist_cons_cons_le C a b (src s) _).trans (by have := ih he; omega)

/-- **Wagner–Fischer, Theorem 1** ([WagnerFischer1974], §3, p. 171): under the metric criterion
`C.IsMetric`, the table entry `editDist C x y` is the minimum cost of a sequence of weighted
single-letter edits from `x` to `y`. -/
theorem isLeast_editDist_editSeq (C : Costs α) (hC : C.IsMetric) (x y : List α) :
    IsLeast {w | EditSeq C x y w} (editDist C x y) := by
  refine ⟨?_, fun w hw => ?_⟩
  · change EditSeq C x y (editDist C x y)
    simpa only [src_optScript, tgt_optScript, cost_optScript] using
      (optScript C x y).editSeq C
  · have bound := hw.apply_le_add (editDist C x) fun {a b c} hab => by
      have hab' : WeightedEdit C (optScript C x a).tgt b c := by rwa [tgt_optScript]
      simpa only [src_optScript, cost_optScript] using
        dist_le_cost_add hC (optScript C x a) hab'
    simpa only [editDist_self_eq_zero C hC.sub_self, Nat.zero_add] using bound

/-- Under `C.IsMetric`, edit distance satisfies the triangle inequality on words. -/
theorem editDist_triangle (C : Costs α) (hC : C.IsMetric) (x y z : List α) :
    editDist C x z ≤ editDist C x y + editDist C y z :=
  (isLeast_editDist_editSeq C hC x z).2 <|
    (isLeast_editDist_editSeq C hC x y).1.trans (isLeast_editDist_editSeq C hC y z).1

/-- Under symmetric letter costs `C.IsSymmetric`, edit distance is symmetric on words. -/
theorem editDist_comm (C : Costs α) (hC : C.IsSymmetric) (x y : List α) :
    editDist C x y = editDist C y x := by
  have le_rev (u v : List α) : editDist C u v ≤ editDist C v u := by
    have hs := revScript_spec hC (optScript C v u)
    have hle := editDist_le_cost C (revScript (optScript C v u))
    simpa only [hs.1, hs.2.1, hs.2.2, src_optScript, tgt_optScript, cost_optScript] using hle
  exact le_antisymm (le_rev x y) (le_rev y x)

/-- If `sub a a = 0` and every deletion, insertion, and nontrivial replacement has strictly
positive cost, then `editDist C x y = 0` holds if and only if `x = y`. -/
theorem editDist_eq_zero_iff (C : Costs α) (hsub_self : ∀ a, C.sub a a = 0)
    (hdel : ∀ a, 0 < C.del a) (hins : ∀ b, 0 < C.ins b)
    (hsub_pos : ∀ {a b}, a ≠ b → 0 < C.sub a b) {x y : List α} :
    editDist C x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ editDist_self_eq_zero C hsub_self x⟩
  have hcost : (optScript C x y).cost C = 0 := h ▸ cost_optScript C x y
  suffices ∀ s : EditScript α, s.cost C = 0 → s.src = s.tgt from
    by simpa only [src_optScript, tgt_optScript] using this (optScript C x y) hcost
  intro s hs
  induction s with
  | nil => simp only [src_nil, tgt_nil]
  | cons o s ih =>
    rw [cost_cons, Nat.add_eq_zero_iff] at hs
    rcases o with a | b | ⟨a, b⟩
    · exact absurd hs.1 (hdel a).ne'
    · exact absurd hs.1 (hins b).ne'
    · by_cases hab : a = b
      · subst hab; simp only [src_cons, tgt_cons, EditOp.src, EditOp.tgt, ih hs.2]
      · exact absurd hs.1 (hsub_pos hab).ne'

end Cslib.Algorithms.Lean.EditDistance
