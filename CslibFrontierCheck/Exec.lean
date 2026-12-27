/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (standalone zero-TCB explicit-state checker)

/-!
# Executable transition-system views and diff formatting

Pure, total, dependency-free (`Init` only) data structures describing finite-branching
executable labeled transition systems, weak and strong fairness action groups, `P ~> Q`
leads-to properties, and field-level diff rendering for counterexample traces.

This module lives in `CslibFrontierCheck`, strictly outside the audited `CslibFrontier`
library, and deliberately avoids importing `Mathlib`, `Cslib`, or `Lean` so native
model-checking executables stay small and compile without the Lean compiler library.

## Main definitions

* `CslibFrontierCheck.DiffState`: named-field view of a state for diff-style trace printing.
* `CslibFrontierCheck.FairGroup`: named weak- or strong-fairness group over action labels.
* `CslibFrontierCheck.ExecLeadsTo`: named `P ~> Q` leads-to liveness property.
* `CslibFrontierCheck.ExecSpec`: executable finite-branching transition-system view, with
  `ExecSpec.validTrace`, `ExecSpec.traceEnd`, `ExecSpec.ofDiff`, and `ExecSpec.ofStepFn`.
-/

public section

namespace CslibFrontierCheck

/-! ### Field-level diff display -/

/-- Named-field view of a state for diff-style counterexample trace printing. -/
class DiffState (σ : Type) where
  /-- Return `(fieldName, renderedValue)` pairs in display order. -/
  fields : σ → Array (String × String)

/-- Render only the fields that changed between `prev` and `curr`. -/
def DiffState.renderDiff {σ : Type} [DiffState σ] (prev curr : σ) : String :=
  let fp := DiffState.fields prev
  let fc := DiffState.fields curr
  let lines := Id.run do
    let mut out : Array String := #[]
    for h : i in *...fc.size do
      let (k, vc) := fc[i]
      match fp[i]? with
      | some (kp, vp) =>
        if kp == k then
          if vp != vc then out := out.push s!"  {k}: {vp}  ->  {vc}"
        else
          out := out.push s!"  {k} = {vc}"
      | none => out := out.push s!"  {k} = {vc}"
    return out
  if lines.isEmpty then "  (unchanged)" else String.intercalate "\n" lines.toList

/-- Render all fields of a state, one `field = value` line per entry. -/
def DiffState.renderFull {σ : Type} [DiffState σ] (s : σ) : String :=
  let lines := (DiffState.fields s).map fun (k, v) => s!"  {k} = {v}"
  String.intercalate "\n" lines.toList

/-! ### Executable finite-branching transition view -/

/-- A named fairness group (weak or strong) over action labels. -/
structure FairGroup (Act : Type) where
  /-- Human-readable label for diagnostics. -/
  name : String
  /-- Membership predicate selecting actions belonging to this group. -/
  mem : Act → Bool

/-- A named `P ~> Q` (leads-to) liveness property over executable states: every reachable
state satisfying `lhs` must eventually be followed (possibly immediately) by a state
satisfying `rhs` along every fair execution. -/
structure ExecLeadsTo (σ : Type) where
  /-- Human-readable property name. -/
  name : String
  /-- Trigger predicate `P`. -/
  lhs : σ → Bool
  /-- Goal predicate `Q`. -/
  rhs : σ → Bool

/-- Executable finite-branching view of a labeled transition system.

`BEq` and `Hashable` are deliberately omitted from the structure header so `ExecSpec`
values can be constructed and related to relational specifications without fixing or
duplicating typeclass instances; the checker requests them at the call site. -/
structure ExecSpec (σ Act : Type) where
  /-- Finite array of initial states. -/
  inits : Array σ
  /-- Enabled outgoing transitions from a state. -/
  actions : σ → Array (Act × σ)
  /-- Human-readable action label. -/
  actLabel : Act → String
  /-- Render an initial state in a counterexample trace. -/
  showState : σ → String
  /-- Render the diff from `prev` to `curr` in a counterexample trace. -/
  diffState : σ → σ → String
  /-- Weak-fairness action groups (`WF`). -/
  wfGroups : Array (FairGroup Act) := #[]
  /-- Strong-fairness action groups (`SF`). -/
  sfGroups : Array (FairGroup Act) := #[]
  /-- Optional symmetry canonicalizer (rejected when checking liveness or action
  properties). -/
  canon? : Option (σ → σ) := none

namespace ExecSpec

variable {σ Act : Type}

/-- Replay a finite sequence of `(action, nextState)` pairs from `s₀` against `E.actions`. -/
@[expose]
def validTrace [BEq σ] [BEq Act] (E : ExecSpec σ Act) (s₀ : σ) :
    List (Act × σ) → Bool
  | [] => true
  | (a, s') :: rest => (E.actions s₀).contains (a, s') && E.validTrace s' rest

/-- Final state of a trace starting at `s₀`. -/
@[expose]
def traceEnd (s₀ : σ) : List (Act × σ) → σ
  | [] => s₀
  | (_, s') :: rest => traceEnd s' rest

/-- The empty trace is always valid from any starting state. -/
@[simp, scoped grind =]
theorem validTrace_nil [BEq σ] [BEq Act] (E : ExecSpec σ Act) (s₀ : σ) :
    E.validTrace s₀ [] = true := rfl

/-- A nonempty trace is valid iff its first step is in `E.actions s₀` and the tail is valid. -/
@[simp, scoped grind =]
theorem validTrace_cons [BEq σ] [BEq Act] (E : ExecSpec σ Act) (s₀ : σ)
    (a : Act) (s' : σ) (rest : List (Act × σ)) :
    E.validTrace s₀ ((a, s') :: rest) =
      ((E.actions s₀).contains (a, s') && E.validTrace s' rest) := rfl

/-- The final state of the empty trace is the starting state. -/
@[simp, scoped grind =]
theorem traceEnd_nil (s₀ : σ) : traceEnd (Act := Act) s₀ [] = s₀ := rfl

/-- The final state of a nonempty trace is the final state of its tail. -/
@[simp, scoped grind =]
theorem traceEnd_cons (s₀ : σ) (a : Act) (s' : σ) (rest : List (Act × σ)) :
    traceEnd s₀ ((a, s') :: rest) = traceEnd s' rest := rfl

/-- Concatenating two traces composes `traceEnd`. -/
@[simp, scoped grind =]
theorem traceEnd_append (s₀ : σ) (xs ys : List (Act × σ)) :
    traceEnd s₀ (xs ++ ys) = traceEnd (traceEnd s₀ xs) ys := by
  induction xs generalizing s₀ with
  | nil => rfl
  | cons hd tl ih => exact ih hd.2

/-- Concatenating two traces is valid iff the prefix is valid and the suffix is valid from
the prefix's end state. -/
@[simp, scoped grind =]
theorem validTrace_append [BEq σ] [BEq Act] (E : ExecSpec σ Act) (s₀ : σ)
    (xs ys : List (Act × σ)) :
    E.validTrace s₀ (xs ++ ys) = (E.validTrace s₀ xs && E.validTrace (traceEnd s₀ xs) ys) := by
  induction xs generalizing s₀ with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, s'⟩
    simp [ih, Bool.and_assoc]

/-- Build an `ExecSpec` using a `DiffState` instance for trace formatting. -/
@[expose]
def ofDiff [DiffState σ] (inits : Array σ) (actions : σ → Array (Act × σ))
    (actLabel : Act → String) (wfGroups : Array (FairGroup Act) := #[])
    (sfGroups : Array (FairGroup Act) := #[]) (canon? : Option (σ → σ) := none) :
    ExecSpec σ Act where
  inits := inits
  actions := actions
  actLabel := actLabel
  showState := DiffState.renderFull
  diffState := DiffState.renderDiff
  wfGroups := wfGroups
  sfGroups := sfGroups
  canon? := canon?

/-- Build an `ExecSpec` from a deterministic partial step function `step?` and a
per-state candidate-action enumerator `candidates`. -/
@[expose]
def ofStepFn [DiffState σ] (inits : Array σ) (candidates : σ → Array Act)
    (step? : σ → Act → Option σ) (actLabel : Act → String)
    (wfGroups : Array (FairGroup Act) := #[])
    (sfGroups : Array (FairGroup Act) := #[]) (canon? : Option (σ → σ) := none) :
    ExecSpec σ Act :=
  ofDiff inits
    (fun s => (candidates s).filterMap fun a => (step? s a).map fun s' => (a, s'))
    actLabel wfGroups sfGroups canon?

/-- Every transition emitted by `ofStepFn` satisfies `step? s a = some s'`. -/
theorem mem_actions_ofStepFn [DiffState σ] {inits : Array σ} {candidates : σ → Array Act}
    {step? : σ → Act → Option σ} {actLabel : Act → String}
    {wfGroups sfGroups : Array (FairGroup Act)} {canon? : Option (σ → σ)}
    {s s' : σ} {a : Act}
    (h : (a, s') ∈ (ofStepFn inits candidates step? actLabel wfGroups sfGroups canon?).actions s) :
    a ∈ candidates s ∧ step? s a = some s' := by
  simp only [ofStepFn, ofDiff, Array.mem_filterMap, Option.map_eq_some_iff] at h
  rcases h with ⟨b, hb, t, ht, heq⟩
  cases heq
  exact ⟨hb, ht⟩

end ExecSpec

end CslibFrontierCheck

end
