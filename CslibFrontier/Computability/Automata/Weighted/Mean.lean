/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.List.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Averaging binary choices in a weighted automaton

A schedule is a list of pairs of letters, presented as functions `Bool → Ω`. Its mean suffix
vector is obtained by averaging the two transition operators at each position, then applying
them backwards to the final vector. The representation may have signed weights: the identity
uses linearity, with no positivity assumption on its coordinates or transitions.

`List.sections` enumerates the words obtained from the schedule with multiplicity. In
particular, a round whose two letters coincide still contributes two equally likely choices.
`meanTail_eq` identifies the compact suffix contraction with the sum over all `2 ^ n` choices;
`dotProduct_meanTail_eq` gives the corresponding scalar mean for any initial vector.

## Main definitions

* `Cslib.Automata.Weighted.Rep.meanTail`: the mean suffix vector of a binary schedule.

## Main results

* `Cslib.Automata.Weighted.Rep.meanTail_eq`: exact sum semantics for the mean suffix vector.
* `Cslib.Automata.Weighted.Rep.dotProduct_meanTail_eq`: exact scalar mean semantics.
-/

public section

namespace Cslib.Automata.Weighted.Rep

open Matrix

variable {F Ω Q : Type*} [Field F] [Fintype Q]

/-- Average the two transition operators at each position of a binary schedule, applying
the resulting operators to the final vector from right to left. -/
def meanTail (r : Rep F Ω Q) : List (Bool → Ω) → Q → F
  | [] => r.gam
  | a :: rounds =>
      let v := r.meanTail rounds
      (2 : F)⁻¹ • (r.mu (a true) *ᵥ v + r.mu (a false) *ᵥ v)

@[simp] theorem meanTail_nil (r : Rep F Ω Q) : r.meanTail [] = r.gam := by
  rw [meanTail]

@[simp] theorem meanTail_cons (r : Rep F Ω Q) (a : Bool → Ω)
    (rounds : List (Bool → Ω)) :
    r.meanTail (a :: rounds) = (2 : F)⁻¹ •
      (r.mu (a true) *ᵥ r.meanTail rounds + r.mu (a false) *ᵥ r.meanTail rounds) := by
  rw [meanTail]

/-- The mean suffix contraction multiplied by the number of binary choices is the sum of
the suffix vectors of all words, counting repeated letters with their multiplicities. -/
theorem meanTail_eq [NeZero (2 : F)] (r : Rep F Ω Q) (rounds : List (Bool → Ω)) :
    (2 : F) ^ rounds.length • r.meanTail rounds =
      ((rounds.map fun a => [a true, a false]).sections.map r.tail).sum := by
  induction rounds with
  | nil => simp [tail]
  | cons a rounds ih =>
    let T : (Q → F) →+ (Q → F) :=
      { toFun := fun v => r.mu (a true) *ᵥ v + r.mu (a false) *ᵥ v
        map_zero' := by simp
        map_add' := fun x y => by
          simp only [Matrix.mulVec_add]
          exact add_add_add_comm _ _ _ _ }
    have hsum :
        (((a :: rounds).map fun a => [a true, a false]).sections.map r.tail).sum =
          T (((rounds.map fun a => [a true, a false]).sections.map r.tail).sum) := by
      simp only [List.map_cons, List.sections, List.flatMap_def, List.map_flatten,
        List.sum_flatten, List.map_map, Function.comp_def, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, tail]
      exact List.sum_map_hom _ r.tail T
    rw [List.length_cons, pow_succ, meanTail_cons, smul_smul, mul_assoc,
      mul_inv_cancel₀ (NeZero.ne (2 : F)), mul_one, smul_add,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ih]
    exact hsum.symm

/-- Contracting the mean suffix vector against any initial vector gives the uniform mean
over all binary choices, including duplicate letters and the empty schedule. -/
theorem dotProduct_meanTail_eq [NeZero (2 : F)] (r : Rep F Ω Q)
    (rounds : List (Bool → Ω)) (v : Q → F) :
    v ⬝ᵥ r.meanTail rounds =
      ((rounds.map fun a => [a true, a false]).sections.map
        (fun word => v ⬝ᵥ r.tail word)).sum / (2 : F) ^ rounds.length := by
  let L : (Q → F) →+ F :=
    { toFun := fun w => v ⬝ᵥ w
      map_zero' := by simp
      map_add' := dotProduct_add v }
  apply (eq_div_iff (pow_ne_zero _ (NeZero.ne (2 : F)))).2
  have h := congrArg L (r.meanTail_eq rounds)
  rw [map_list_sum, List.map_map] at h
  simpa only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_smul, smul_eq_mul,
    Function.comp_def, mul_comm] using h

end Cslib.Automata.Weighted.Rep
