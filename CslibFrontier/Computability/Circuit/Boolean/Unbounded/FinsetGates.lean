/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Gates over finite sets of unbounded fan-in formulas

Over the unbounded fan-in basis, `orOver s f` and `andOver s f` are the disjunction and the
conjunction of the formulas `f a` for `a` in the finite set `s`, as one gate of fan-in `#s`.

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.orOver`, `Cslib.Circuits.Boolean.Unbounded.andOver`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_orOver_eq_true_iff`,
  `Cslib.Circuits.Boolean.Unbounded.eval_andOver_eq_true_iff`: their meaning.
* `Cslib.Circuits.Boolean.Unbounded.size_orOver`, `size_andOver`, `depth_orOver_le`,
  `depth_andOver_le`: their size and depth.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Finset

variable {n : ℕ} {α : Type*} (s : Finset α) (f : α → Formula signature n)

/-- The disjunction of the formulas `f a` for `a ∈ s`, as one gate. -/
noncomputable def orOver : Formula signature n :=
  .gate (.or #s) fun i => f (s.equivFin.symm i)

/-- The conjunction of the formulas `f a` for `a ∈ s`, as one gate. -/
noncomputable def andOver : Formula signature n :=
  .gate (.and #s) fun i => f (s.equivFin.symm i)

private theorem exists_fin_iff (p : α → Prop) :
    (∃ i : Fin #s, p (s.equivFin.symm i)) ↔ ∃ a ∈ s, p a :=
  ⟨fun ⟨i, h⟩ => ⟨_, (s.equivFin.symm i).property, h⟩,
    fun ⟨a, ha, h⟩ => ⟨s.equivFin ⟨a, ha⟩, by rwa [Equiv.symm_apply_apply]⟩⟩

private theorem sum_fin (g : α → ℕ) : ∑ i : Fin #s, g (s.equivFin.symm i) = ∑ a ∈ s, g a :=
  (Equiv.sum_comp s.equivFin.symm fun a : s => g a).trans (sum_coe_sort s g)

/-- `orOver s f` is true exactly when some `f a` with `a ∈ s` is. -/
theorem eval_orOver_eq_true_iff (x : Fin n → Bool) :
    (orOver s f).eval interpretation x = true ↔ ∃ a ∈ s, (f a).eval interpretation x = true := by
  rw [orOver, Formula.eval_gate, interpretation_or, decide_eq_true_iff]
  exact exists_fin_iff s fun a => (f a).eval interpretation x = true

/-- `andOver s f` is true exactly when every `f a` with `a ∈ s` is. -/
theorem eval_andOver_eq_true_iff (x : Fin n → Bool) :
    (andOver s f).eval interpretation x = true ↔ ∀ a ∈ s, (f a).eval interpretation x = true := by
  rw [andOver, Formula.eval_gate, interpretation_and, decide_eq_true_iff]
  have h := not_congr (exists_fin_iff s fun a => ¬(f a).eval interpretation x = true)
  simpa only [not_exists, not_not, not_and] using h

/-- The size of `orOver s f`: the sizes of the formulas and one gate. -/
theorem size_orOver : (orOver s f).size = ∑ a ∈ s, (f a).size + 1 := by
  rw [orOver, Formula.size_gate]
  exact congrArg (· + 1) (sum_fin s fun a => (f a).size)

/-- The size of `andOver s f`: the sizes of the formulas and one gate. -/
theorem size_andOver : (andOver s f).size = ∑ a ∈ s, (f a).size + 1 := by
  rw [andOver, Formula.size_gate]
  exact congrArg (· + 1) (sum_fin s fun a => (f a).size)

variable {s f} {D : ℕ}

/-- `orOver s f` is one level deeper than its formulas. -/
theorem depth_orOver_le (h : ∀ a ∈ s, (f a).depth ≤ D) : (orOver s f).depth ≤ D + 1 := by
  rw [orOver, Formula.depth_gate]
  exact Nat.succ_le_succ (Finset.sup_le fun i _ => h _ (s.equivFin.symm i).property)

/-- `andOver s f` is one level deeper than its formulas. -/
theorem depth_andOver_le (h : ∀ a ∈ s, (f a).depth ≤ D) : (andOver s f).depth ≤ D + 1 := by
  rw [andOver, Formula.depth_gate]
  exact Nat.succ_le_succ (Finset.sup_le fun i _ => h _ (s.equivFin.symm i).property)

end Cslib.Circuits.Boolean.Unbounded
