/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Automata.DPDA.Compl
import CslibFrontier.Computability.Languages.DeterministicContextFree

/-! # Acceptance by a deterministic pushdown automaton -/

set_option linter.privateModule false

namespace Cslib

open Automata

/-- Reading `true` pushes a marker. The epsilon move pops it and enters the accepting state. -/
private def oneSymbol : DPDA Bool Bool Bool where
  start := false
  bottom := false
  accept := {true}
  transition
    | false, false, some true => some { state := false, replacement := [true, false] }
    | false, true, none => some { state := true, replacement := [] }
    | _, _, _ => none
  epsilon_exclusive q γ a := by cases q <;> cases γ <;> cases a <;> simp

private theorem run_to_final (rest : List Bool) :
    Relation.ReflTransGen oneSymbol.Step (oneSymbol.initial (true :: rest))
      ⟨true, rest, [false]⟩ :=
  (Relation.ReflTransGen.single
    (DPDA.step_of_epsilon (tail := [false]) (move := ⟨true, []⟩) rfl)).head
      (DPDA.step_of_symbol (tail := []) (move := ⟨false, [true, false]⟩) rfl)

example : [true] ∈ Acceptor.language oneSymbol := by
  rw [Acceptor.mem_language, DPDA.accepts_iff]
  exact ⟨true, rfl, [false], run_to_final []⟩

example : [true, false] ∉ Acceptor.language oneSymbol := by
  rw [Acceptor.mem_language, DPDA.accepts_iff]
  rintro ⟨q, hq, stack, run⟩
  have hq' : q = true := hq
  subst q
  have stuck (input stack : List Bool) (c : DPDA.Config Bool Bool Bool) :
      ¬oneSymbol.Step ⟨true, input, stack⟩ c := by
    cases stack with
    | nil => exact nofun
    | cons γ tail =>
      cases γ <;> cases input with
      | nil => exact nofun
      | cons a rest => cases a <;> exact nofun
  have unique : Relator.RightUnique oneSymbol.Step := by
    intro a b c hab hac
    exact DPDA.step_deterministic hab hac
  rcases Relation.ReflTransGen.total_of_right_unique unique (run_to_final [false]) run with h | h
  · have equal := (Relation.reflTransGen_iff_eq (stuck [false] [false])).mp h
    cases congrArg DPDA.Config.input equal
  · have equal := (Relation.reflTransGen_iff_eq (stuck [] stack)).mp h
    cases congrArg DPDA.Config.input equal

example : [] ∉ Acceptor.language oneSymbol := by
  rw [Acceptor.mem_language, DPDA.accepts_iff]
  rintro ⟨q, hq, stack, run⟩
  have stuck (c : DPDA.Config Bool Bool Bool) : ¬ oneSymbol.Step (oneSymbol.initial []) c :=
    nofun
  have equal := (Relation.reflTransGen_iff_eq stuck).mp run
  have state := congrArg DPDA.Config.state equal
  change q = false at state
  rw [state] at hq
  cases hq

example : Language.IsDeterministicContextFree (Acceptor.language oneSymbol) :=
  ⟨inferInstance, Bool, Bool, inferInstance, inferInstance, oneSymbol, rfl⟩

example : Language.IsDeterministicContextFree (Acceptor.language oneSymbol)ᶜ :=
  Language.IsDeterministicContextFree.compl
    ⟨inferInstance, Bool, Bool, inferInstance, inferInstance, oneSymbol, rfl⟩

example : [] ∈ Acceptor.language oneSymbol.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, DPDA.accepts_iff]
  rintro ⟨q, hq, _, run⟩
  have stuck (c : DPDA.Config Bool Bool Bool) : ¬ oneSymbol.Step (oneSymbol.initial []) c := nofun
  have hstate : q = false :=
    congrArg DPDA.Config.state ((Relation.reflTransGen_iff_eq stuck).mp run)
  rw [hstate] at hq
  cases hq

example : [true] ∉ Acceptor.language oneSymbol.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, not_not, DPDA.accepts_iff]
  exact ⟨true, rfl, [false], run_to_final []⟩

/-- A DPDA that toggles between a non-accepting start state and an accepting state in an
infinite ε-cycle, so it accepts `[]` and rejects every nonempty word. -/
private def epsCycleAccepting : DPDA Bool Bool Unit where
  start := false
  bottom := ()
  accept := {true}
  transition
    | false, (), none => some { state := true, replacement := [()] }
    | true, (), none => some { state := false, replacement := [()] }
    | _, _, _ => none
  epsilon_exclusive q γ a := by
    cases q
    · cases γ
      cases a <;> simp
    · cases γ
      cases a <;> simp

private theorem epsCycleAccepting_step_input_eq {c d : DPDA.Config Bool Bool Unit}
    (h : epsCycleAccepting.Step c d) : d.input = c.input := by
  cases c with
  | mk q inp st =>
    cases st with
    | nil => simp [DPDA.Step, DPDA.step?, DPDA.enabledMove?] at h
    | cons γ tail =>
      cases γ
      have htr : ∃ q', epsCycleAccepting.transition q () none = some ⟨q', [()]⟩ := by
        cases q
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
      rcases htr with ⟨q', hq'⟩
      cases DPDA.step_deterministic h (DPDA.step_of_epsilon hq')
      rfl

example : [] ∉ Acceptor.language epsCycleAccepting.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, not_not, DPDA.accepts_iff]
  exact ⟨true, rfl, [()], Relation.ReflTransGen.single
    (DPDA.step_of_epsilon (M := epsCycleAccepting) (tail := []) (move := ⟨true, [()]⟩) rfl)⟩

example (a : Bool) (rest : List Bool) :
    (a :: rest) ∈ Acceptor.language epsCycleAccepting.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, DPDA.accepts_iff]
  rintro ⟨q, _, stack, hrun⟩
  have hinp : ∀ {c d : DPDA.Config Bool Bool Unit},
      Relation.ReflTransGen epsCycleAccepting.Step c d → d.input = c.input := by
    intro c d h
    induction h with
    | refl => rfl
    | tail _ hstep ih => exact (epsCycleAccepting_step_input_eq hstep).trans ih
  exact absurd (hinp hrun) (by simp [DPDA.initial])

/-- A DPDA with an unbounded-stack non-accepting ε-loop (`() ↦ [(), ()]`), accepting nothing. -/
private def epsPushLoopRejecting : DPDA Unit Bool Unit where
  start := ()
  bottom := ()
  accept := ∅
  transition
    | (), (), none => some { state := (), replacement := [(), ()] }
    | _, _, _ => none
  epsilon_exclusive
    | (), (), _ => by simp

example (w : List Bool) : w ∈ Acceptor.language epsPushLoopRejecting.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, DPDA.accepts_iff]
  rintro ⟨_, hq, _, _⟩
  exact hq

/-- A DPDA that accepts immediately in its start state and then pops the stack empty via ε,
leaving it stuck on any nonempty input. -/
private def acceptThenPopEmpty : DPDA Bool Bool Unit where
  start := true
  bottom := ()
  accept := {true}
  transition
    | true, (), none => some { state := false, replacement := [] }
    | _, _, _ => none
  epsilon_exclusive
    | true, (), _ => by simp
    | false, (), _ => by simp

example : [] ∉ Acceptor.language acceptThenPopEmpty.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, not_not, DPDA.accepts_iff]
  exact ⟨true, rfl, [()], .refl⟩

example (a : Bool) (rest : List Bool) :
    (a :: rest) ∈ Acceptor.language acceptThenPopEmpty.compl := by
  rw [Acceptor.mem_language, DPDA.accepts_compl_iff, DPDA.accepts_iff]
  rintro ⟨q, hq, stack, hrun⟩
  rcases Relation.ReflTransGen.cases_head hrun with h0 | ⟨c₁, hstep₁, hrest⟩
  · exact absurd (congrArg DPDA.Config.input h0) (by simp [DPDA.initial])
  · have hc₁ : c₁ = ⟨false, a :: rest, []⟩ :=
      DPDA.step_deterministic hstep₁
        (DPDA.step_of_epsilon (M := acceptThenPopEmpty) (tail := []) (move := ⟨false, []⟩) rfl)
    subst hc₁
    have hstuck (c : DPDA.Config Bool Bool Unit) :
        ¬ acceptThenPopEmpty.Step ⟨false, a :: rest, []⟩ c := nofun
    exact absurd (congrArg DPDA.Config.input ((Relation.reflTransGen_iff_eq hstuck).mp hrest))
      (by simp)

end Cslib
