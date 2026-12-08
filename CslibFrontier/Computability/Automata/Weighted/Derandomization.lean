/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Mean
public import CslibFrontier.Computability.Automata.Weighted.Rounding

/-!
# Derandomization by prepared suffix contractions

`Rep.prepare` constructs the mean suffix vectors by a backward recurrence and associates each
binary letter choice with the corresponding suffix vector. `Rep.derandomize` rounds the
resulting schedule and returns an allowed word whose represented value is at most the uniform
mean over all binary choices. Vectors are represented by functions; this construction does not
specify how their coordinates are evaluated or stored.

The guarantee permits arbitrary signed representation weights. Exact preparation makes every
directional residual in `Rep.round` vanish, for every prefix row; the resulting guarantee is
then an instance of the residual certificate from `Rounding`.

## Main definitions

* `Rep.PreparedRounding`: the initial mean vector and the suffix-annotated rounds.
* `Rep.prepare`: construct the mean suffix annotations.
* `Rep.derandomize`: construct a word by rounding the prepared schedule.

## Main results

* `Rep.round_prepare_residual`: exact preparation has zero residual for every prefix vector.
* `Rep.derandomize_spec`: allowed output whose value is at most the exact uniform mean.
-/

public section

namespace Cslib.Automata.Weighted.Rep

open Matrix

/-- A binary schedule annotated with all suffix vectors needed by the forward rounding pass. -/
structure PreparedRounding (F Ω Q : Type*) where
  /-- The contraction of the entire schedule. -/
  initial : Q → F
  /-- Each letter choice paired with the contraction of its remaining suffix. -/
  steps : List (RoundingStep F Ω Q)

variable {F Ω Q : Type*} [Field F] [Fintype Q]

/-- Prepare the exact mean suffix vectors from the end of the schedule to its start.
The result can be passed directly to `Rep.round`. -/
@[expose] def prepare (r : Rep F Ω Q) : List (Bool → Ω) → PreparedRounding F Ω Q
  | [] => ⟨r.gam, []⟩
  | a :: rounds =>
      let p := r.prepare rounds
      ⟨(2 : F)⁻¹ • (r.mu (a true) *ᵥ p.initial + r.mu (a false) *ᵥ p.initial),
        ⟨a, p.initial⟩ :: p.steps⟩

/-- The initial prepared vector is the mean contraction of the whole schedule. -/
@[simp] theorem prepare_initial (r : Rep F Ω Q) (rounds : List (Bool → Ω)) :
    (r.prepare rounds).initial = r.meanTail rounds := by
  induction rounds with
  | nil => simp [prepare]
  | cons a rounds ih => simp [prepare, ih]

/-- Preparing suffix vectors leaves the letter choices and their order unchanged. -/
@[simp] theorem prepare_letters (r : Rep F Ω Q) (rounds : List (Bool → Ω)) :
    (r.prepare rounds).steps.map RoundingStep.letter = rounds := by
  induction rounds with
  | nil => rfl
  | cons a rounds ih => simp [prepare, ih]

variable [LinearOrder F] [IsStrictOrderedRing F]

omit [IsStrictOrderedRing F] in
/-- Every local residual and the terminal correction vanish under exact suffix preparation,
regardless of the signed prefix vector used by the rounding pass. -/
theorem round_prepare_residual (r : Rep F Ω Q) (rounds : List (Bool → Ω)) (u : Q → F) :
    (r.round (r.prepare rounds).steps u (r.prepare rounds).initial).residual = 0 := by
  induction rounds generalizing u with
  | nil => simp [prepare, round]
  | cons a rounds ih =>
      simp only [prepare, round, sub_self, dotProduct_zero, zero_add]
      exact ih _

/-- Prepare suffix contractions and greedily construct a word of value no greater than the
uniform mean. -/
@[expose] def derandomize (r : Rep F Ω Q) (rounds : List (Bool → Ω)) : List Ω :=
  let p := r.prepare rounds
  (r.round p.steps r.lam p.initial).word

/-- The constructed word is an allowed choice sequence, and its represented value does not
exceed the uniform mean over the binary choices. Repeated letters retain their multiplicities
in the average; internal representation weights may be negative. -/
theorem derandomize_spec (r : Rep F Ω Q) (rounds : List (Bool → Ω)) :
    r.derandomize rounds ∈ (rounds.map fun a => [a true, a false]).sections ∧
      r.series (r.derandomize rounds) ≤
        ((rounds.map fun a => [a true, a false]).sections.map r.series).sum /
          (2 : F) ^ rounds.length := by
  have hchoices :
      ((r.prepare rounds).steps.map fun s => [s.letter true, s.letter false]) =
        rounds.map fun a => [a true, a false] := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map fun a => [a true, a false]) (r.prepare_letters rounds)
  have hword := (r.round_spec (r.prepare rounds).steps r.lam (r.prepare rounds).initial).1
  rw [hchoices] at hword
  have hle := r.round_le (r.prepare rounds).steps (r.prepare rounds).initial
  rw [r.round_prepare_residual, add_zero, r.prepare_initial] at hle
  refine ⟨hword, ?_⟩
  simpa (config := { unfoldPartialApp := true }) only
    [derandomize, prepare_initial, r.dotProduct_meanTail_eq rounds r.lam, series] using hle

end Cslib.Automata.Weighted.Rep
