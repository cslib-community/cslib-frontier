/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP
public import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Positivity

/-!
# Unsatisfiability value of constraint satisfaction problems

The **unsatisfiability value** `CSP.unsatVal sem F` of a CSP instance `F : CSP Rel V` under a
relation semantics `sem : Rel → List D → Bool` is the least proportion of its constraints, counted
with multiplicity, that an assignment `σ : V → D` falsifies, or `1` when no assignment `V → D`
exists (i.e. `V` is nonempty and `D` is empty). Defining the empty-assignment-space case as `1`
rather than `ℝ`'s `⨅` default `0` ensures `CSP.unsatVal sem F ∈ [0, 1]` unconditionally
(`CSP.unsatVal_nonneg`, `CSP.unsatVal_le_one`) and makes value zero characterize satisfiability
for every variable type `V` and domain `D` (`CSP.unsatVal_eq_zero_iff`), mirroring
`Cslib.Logic.PL.CNF.unsatVal`. Whenever an assignment exists (`Nonempty (V → D)`), the minimum is
attained (`CSP.exists_countUnsat_div_eq_unsatVal`) and the empty system has value zero
(`CSP.unsatVal_nil`); `1 - F.unsatVal sem` is the maximization value of `F`.

## Main definitions

* `Cslib.Logic.PL.CSP.unsatVal`: the least proportion of violated constraints (or `1` if no
  assignment exists).

## Main results

* `Cslib.Logic.PL.CSP.unsatVal_le`, `Cslib.Logic.PL.CSP.le_unsatVal_iff`: bounds by per-assignment
  violation proportions.
* `Cslib.Logic.PL.CSP.exists_countUnsat_div_eq_unsatVal`: the infimum is attained whenever an
  assignment exists.
* `Cslib.Logic.PL.CSP.unsatVal_eq_zero_iff`: value zero characterizes satisfiability
  unconditionally.
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {Rel V D : Type*}

/-- The **unsatisfiability value** of a CSP instance: the least proportion of its constraints,
counted with multiplicity, that an assignment `σ : V → D` falsifies, or `1` when no assignment
`V → D` exists (so unsatisfiable empty-domain instances do not collapse to `0`). The empty
instance has value zero whenever an assignment exists (`CSP.unsatVal_nil`). -/
noncomputable def CSP.unsatVal (sem : Rel → List D → Bool) (F : CSP Rel V) : ℝ :=
  open Classical in
  if Nonempty (V → D) then
    ⨅ σ : V → D, (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length
  else 1

namespace CSP

variable (sem : Rel → List D → Bool) (F : CSP Rel V)

private theorem bddBelow_range_countUnsat_div :
    BddBelow (Set.range fun σ : V → D =>
      (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length) :=
  ⟨0, Set.forall_mem_range.2 fun _ => by positivity⟩

/-- When no assignment `V → D` exists, the unsatisfiability value is `1`. -/
@[simp]
theorem unsatVal_eq_one_of_isEmpty [IsEmpty (V → D)] : F.unsatVal sem = 1 := by
  simp [unsatVal, not_nonempty_iff.2 ‹IsEmpty (V → D)›]

private theorem unsatVal_of_nonempty [Nonempty (V → D)] :
    F.unsatVal sem =
      ⨅ σ : V → D, (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length := by
  simp [unsatVal, ‹Nonempty (V → D)›]

/-- The value is at most the proportion of constraints falsified by any assignment. -/
theorem unsatVal_le (σ : V → D) :
    F.unsatVal sem ≤ (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length := by
  have : Nonempty (V → D) := ⟨σ⟩
  rw [unsatVal_of_nonempty]
  exact ciInf_le (bddBelow_range_countUnsat_div sem F) σ

/-- The value is nonnegative. -/
theorem unsatVal_nonneg : 0 ≤ F.unsatVal sem := by
  by_cases h : Nonempty (V → D)
  · rw [unsatVal_of_nonempty]
    exact Real.iInf_nonneg fun _ => by positivity
  · have : IsEmpty (V → D) := not_nonempty_iff.1 h
    rw [unsatVal_eq_one_of_isEmpty]
    exact zero_le_one

/-- The value is at most one. -/
theorem unsatVal_le_one : F.unsatVal sem ≤ 1 := by
  by_cases h : Nonempty (V → D)
  · obtain ⟨σ⟩ := h
    refine (unsatVal_le sem F σ).trans ?_
    rcases Nat.eq_zero_or_pos F.length with h0 | hpos
    · simp [h0]
    · exact (div_le_one (by exact_mod_cast hpos)).2 (by exact_mod_cast List.countP_le_length)
  · have : IsEmpty (V → D) := not_nonempty_iff.1 h
    rw [unsatVal_eq_one_of_isEmpty]

/-- A lower bound on the value bounds the proportion falsified by every assignment. -/
theorem le_unsatVal_iff [Nonempty (V → D)] {c : ℝ} :
    c ≤ F.unsatVal sem ↔
      ∀ σ : V → D, c ≤ (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length := by
  rw [unsatVal_of_nonempty]
  exact le_ciInf_iff (bddBelow_range_countUnsat_div sem F)

/-- The minimum is attained: the violation proportions take finitely many values. -/
theorem exists_countUnsat_div_eq_unsatVal [Nonempty (V → D)] :
    ∃ σ : V → D,
      (F.countP (fun c => !Constraint.eval sem σ c) : ℝ) / F.length = F.unsatVal sem := by
  rw [unsatVal_of_nonempty]
  exact (Set.range_nonempty _).csInf_mem <|
    (Set.finite_range fun j : Fin (F.length + 1) => (j : ℝ) / F.length).subset <| by
      rintro _ ⟨σ, rfl⟩
      exact ⟨⟨_, Nat.lt_succ_of_le List.countP_le_length⟩, rfl⟩

/-- **The value vanishes exactly on satisfiable instances.** -/
theorem unsatVal_eq_zero_iff : F.unsatVal sem = 0 ↔ F.Satisfiable sem := by
  by_cases hne : Nonempty (V → D)
  · constructor
    · intro h
      obtain ⟨σ, hσ⟩ := exists_countUnsat_div_eq_unsatVal sem F
      rw [h, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero] at hσ
      rcases hσ with hσ | hσ
      · exact ⟨σ, List.all_eq_true.2 fun c hc => by simpa using List.countP_eq_zero.1 hσ c hc⟩
      · exact ⟨σ, by rw [List.length_eq_zero_iff.1 hσ]; rfl⟩
    · rintro ⟨σ, hσ⟩
      refine le_antisymm ?_ (unsatVal_nonneg sem F)
      have h0 : F.countP (fun c => !Constraint.eval sem σ c) = 0 :=
        List.countP_eq_zero.2 fun c hc => by simp [List.all_eq_true.1 hσ c hc]
      simpa [h0] using unsatVal_le sem F σ
  · have : IsEmpty (V → D) := not_nonempty_iff.1 hne
    simp only [unsatVal_eq_one_of_isEmpty, one_ne_zero, false_iff]
    rintro ⟨σ, _⟩
    exact IsEmpty.false σ

/-- The empty instance has unsatisfiability value zero whenever an assignment exists. -/
@[simp]
theorem unsatVal_nil [Nonempty (V → D)] : CSP.unsatVal sem ([] : CSP Rel V) = 0 :=
  (unsatVal_eq_zero_iff sem []).2 ⟨Classical.arbitrary (V → D), rfl⟩

end CSP

end Cslib.Logic.PL
