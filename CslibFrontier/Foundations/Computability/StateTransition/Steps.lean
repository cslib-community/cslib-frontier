/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Computability.StateTransition

/-!
# Step counts for partial state transitions

A successful iteration of a partial step function is a path in its transition relation with
the same length. This identifies bounded executions with bounded paths and ordinary reachability
with the existence of an execution.
-/

public section

open Relation

namespace StateTransition

/-- Exactly `n` applications of a partial step function reach `b` from `a` precisely when
there is a path of length `n` in its transition relation. -/
theorem flip_bind_iterate_eq_some_iff {σ : Type*} (f : σ → Option σ) (a b : σ) (n : ℕ) :
    (flip bind f)^[n] (some a) = some b ↔ RelatesInSteps (fun x y => y ∈ f x) a b n := by
  induction n generalizing b with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', RelatesInSteps.succ_iff]
    simp only [← ih]
    cases (flip bind f)^[n] (some a) <;> simp [flip, Option.mem_def]

/-- Reachability by partial steps is equivalent to existence of an execution to the same
configuration with a recorded step count. -/
theorem reaches_iff_nonempty_evalsTo {σ : Type*} {f : σ → Option σ} {a b : σ} :
    Reaches f a b ↔ Nonempty (EvalsTo f a (some b)) := by
  refine ⟨fun h => ?_, fun ⟨h⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := h.relatesInSteps
    exact ⟨⟨n, (flip_bind_iterate_eq_some_iff f a b n).mpr hn⟩⟩
  · exact ((flip_bind_iterate_eq_some_iff f a b h.steps).mp h.evals_in_steps).reflTransGen

/-- Execution within a step budget is equivalent to a path within the same budget. -/
theorem evalsToInTime_some_iff_relatesWithinSteps {σ : Type*} (f : σ → Option σ) (a b : σ) (m : ℕ) :
    Nonempty (EvalsToInTime f a (some b) m) ↔
      RelatesWithinSteps (fun x y => y ∈ f x) a b m := by
  constructor
  · rintro ⟨⟨⟨n, hn⟩, hnm⟩⟩
    exact ⟨n, hnm, (flip_bind_iterate_eq_some_iff f a b n).mp hn⟩
  · rintro ⟨n, hnm, hn⟩
    exact ⟨⟨⟨n, (flip_bind_iterate_eq_some_iff f a b n).mpr hn⟩, hnm⟩⟩

end StateTransition
