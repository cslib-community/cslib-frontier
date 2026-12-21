/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CSP.UnsatVal

/-!
# Checked boundary witnesses for `CSP.unsatVal`

* Empty CSP instance over a nonempty domain has `unsatVal = 0` and is satisfiable.
* Contradictory unary constraints on `Bool` have exact `unsatVal = 1 / 2`.
* Empty variable type `Empty` with nonempty domain `Bool` gives `unsatVal = 0` on `[]` and
  `unsatVal = 1` on a falsified nullary constraint.
* Empty-domain negative witness: with `V = ℕ` and `D = Empty`, no assignment `ℕ → Empty` exists,
  so both a nonempty CSP and `[]` are unsatisfiable and have `unsatVal = 1` (never junk `0`),
  consistent with `CSP.unsatVal_eq_zero_iff`.
* Empty-variable + empty-domain boundary (`V = Empty`, `D = Empty`): `Empty → Empty` is nonempty,
  so `[]` is satisfiable with `unsatVal = 0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.CSP.UnsatVal

open Cslib.Logic.PL

private def unaryEqSem (target : Bool) (vals : List Bool) : Bool :=
  vals == [target]

/-- Empty CSP over a nonempty domain has `unsatVal = 0` and is satisfiable. -/
example : CSP.unsatVal unaryEqSem ([] : CSP Bool ℕ) = 0 ∧
    CSP.Satisfiable unaryEqSem ([] : CSP Bool ℕ) :=
  ⟨CSP.unsatVal_nil unaryEqSem, (CSP.unsatVal_eq_zero_iff unaryEqSem []).1
    (CSP.unsatVal_nil unaryEqSem)⟩

/-- Contradictory unary constraints `[x₀ = true, x₀ = false]` have exact `unsatVal = 1 / 2`. -/
example : CSP.unsatVal unaryEqSem ([⟨true, [0]⟩, ⟨false, [0]⟩] : CSP Bool ℕ) = 1 / 2 := by
  let F : CSP Bool ℕ := [⟨true, [0]⟩, ⟨false, [0]⟩]
  have hcount : ∀ σ : ℕ → Bool,
      F.countP (fun c => !Constraint.eval unaryEqSem σ c) = 1 := fun σ => by
    cases h : σ 0 <;> simp [F, Constraint.eval, unaryEqSem, h]
  refine le_antisymm ?_ ((CSP.le_unsatVal_iff unaryEqSem F).2 fun σ => ?_)
  · simpa [hcount, F] using CSP.unsatVal_le unaryEqSem F (fun _ => false)
  · simp [hcount σ, F]

/-- Over empty variable type `Empty` and nonempty domain `Bool`, `[]` has `unsatVal = 0` and an
always-false nullary constraint is unsatisfiable and has `unsatVal = 1`. -/
example : CSP.unsatVal (fun (_ : Unit) (_ : List Bool) => false) ([] : CSP Unit Empty) = 0 ∧
    CSP.unsatVal (fun (_ : Unit) (_ : List Bool) => false)
      ([⟨(), []⟩] : CSP Unit Empty) = 1 := by
  let sem : Unit → List Bool → Bool := fun _ _ => false
  let F : CSP Unit Empty := [⟨(), []⟩]
  refine ⟨CSP.unsatVal_nil sem,
    le_antisymm (CSP.unsatVal_le_one sem F) ((CSP.le_unsatVal_iff sem F).2 fun σ => ?_)⟩
  simp [F, sem, Constraint.eval]

/-- Over an empty domain `Empty` with nonempty variable type `ℕ`, no assignment `ℕ → Empty` exists:
both a nonempty CSP and `[]` are unsatisfiable and evaluate to `unsatVal = 1` (not junk `0`). -/
example : CSP.unsatVal (fun (_ : Unit) (_ : List Empty) => true)
      ([⟨(), [0]⟩] : CSP Unit ℕ) = 1 ∧
    CSP.unsatVal (fun (_ : Unit) (_ : List Empty) => true) ([] : CSP Unit ℕ) = 1 ∧
    ¬ CSP.Satisfiable (fun (_ : Unit) (_ : List Empty) => true)
      ([⟨(), [0]⟩] : CSP Unit ℕ) := by
  have : IsEmpty (ℕ → Empty) := ⟨fun σ => (σ 0).elim⟩
  refine ⟨CSP.unsatVal_eq_one_of_isEmpty _ _, CSP.unsatVal_eq_one_of_isEmpty _ _, ?_⟩
  rintro ⟨σ, _⟩
  exact (σ 0).elim

/-- Over `V = Empty` and `D = Empty`, `Empty → Empty` is nonempty (`Empty.elim`), so `[]` is
satisfiable and has `unsatVal = 0`. -/
example : CSP.unsatVal (fun (_ : Unit) (_ : List Empty) => true)
      ([] : CSP Unit Empty) = 0 ∧
    CSP.Satisfiable (fun (_ : Unit) (_ : List Empty) => true)
      ([] : CSP Unit Empty) := by
  have : Nonempty (Empty → Empty) := ⟨Empty.elim⟩
  exact ⟨CSP.unsatVal_nil _, (CSP.unsatVal_eq_zero_iff _ _).1 (CSP.unsatVal_nil _)⟩

end CslibFrontierTests.Logics.Propositional.CSP.UnsatVal
