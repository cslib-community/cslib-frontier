/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Trace replay with partial steps

For a labelled step function returning `Option`, folding the function over a trace succeeds
exactly when the corresponding labelled multistep relation holds.

## Main results

* `Cslib.LTS.foldlM_eq_some_iff_mTr`: successful replay is equivalent to a labelled
  multistep execution in the graph of the partial step function.
* `Cslib.LTS.MTr.eq_of_length_eq_of_unique_step`: a step relation that uniquely determines its label
  and target has unique equal-length executions.
* `Cslib.LTS.CanReach.trans`: reachability in an LTS is transitive.
* `Cslib.LTS.CanReach.stepL`, `Cslib.LTS.CanReach.stepR`: prepending or appending a single labelled
  transition preserves reachability.
-/

namespace Cslib.LTS

/-- Folding a partial step function over a trace gives the multistep relation of its graph. -/
public theorem foldlM_eq_some_iff_mTr {State Label : Type*}
    (step : State → Label → Option State) (start finish : State) (labels : List Label) :
    labels.foldlM step start = some finish ↔
      (⟨fun s a t => step s a = some t⟩ : LTS State Label).MTr start labels finish := by
  induction labels generalizing start with
  | nil => simp [MTr.nil_iff]
  | cons label labels ih =>
    change (step start label).bind (labels.foldlM step) = some finish ↔ _
    simp only [Option.bind_eq_some_iff, MTr.cons_iff]
    exact exists_congr fun next => and_congr_right fun _ => ih next

/-- If each state determines both the label and target of a step, equal-length executions
from that state have the same trace and final state. This is stronger than label-wise
`LTS.Deterministic`, which allows several different outgoing labels. -/
public theorem MTr.eq_of_length_eq_of_unique_step {State Label : Type*} {lts : LTS State Label}
    (functional : ∀ {s a b t u}, lts.Tr s a t → lts.Tr s b u → a = b ∧ t = u)
    {start firstFinish secondFinish : State} {firstTrace secondTrace : List Label}
    (first : lts.MTr start firstTrace firstFinish)
    (second : lts.MTr start secondTrace secondFinish)
    (length_eq : firstTrace.length = secondTrace.length) :
    firstTrace = secondTrace ∧ firstFinish = secondFinish := by
  induction first generalizing secondTrace secondFinish with
  | refl =>
    have empty : secondTrace = [] := List.length_eq_zero_iff.mp length_eq.symm
    subst secondTrace
    exact ⟨rfl, second.nil_eq lts⟩
  | @stepL start label next labels finish step tail ih =>
    cases second with
    | refl => simp at length_eq
    | @stepL _ otherLabel otherNext otherLabels otherFinish otherStep otherTail =>
      obtain ⟨rfl, rfl⟩ := functional step otherStep
      obtain ⟨rfl, rfl⟩ := ih otherTail (Nat.succ.inj length_eq)
      exact ⟨rfl, rfl⟩

/-- Reachability in an LTS is transitive. -/
public theorem CanReach.trans {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ :=
  h₁.elim fun _ hm₁ => h₂.elim fun _ hm₂ => ⟨_, hm₁.comp _ hm₂⟩

/-- Prepending a single labelled transition preserves reachability. -/
public theorem CanReach.stepL {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μ : Label} (htr : lts.Tr s₁ μ s₂) (hrest : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ :=
  hrest.elim fun tr hm => ⟨μ :: tr, .stepL htr hm⟩

/-- Appending a single labelled transition preserves reachability. -/
public theorem CanReach.stepR {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μ : Label} (hreach : lts.CanReach s₁ s₂) (htr : lts.Tr s₂ μ s₃) :
    lts.CanReach s₁ s₃ :=
  hreach.elim fun tr hm => ⟨tr ++ [μ], hm.stepR _ htr⟩

end Cslib.LTS
