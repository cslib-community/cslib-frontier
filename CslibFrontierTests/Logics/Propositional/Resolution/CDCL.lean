/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation

/-!
# Moves that eager CDCL forbids

Whatever the learning scheme: with the unit clause `a` unassigned, nothing can be decided; once the
clause `¬a` is false, there is no decision, propagation or restart; and a clause whose literal was
falsified before the newest decision is not asserting. The next examples run first-UIP analysis and
one learning step on a conflict over the four clauses on `a` and `b`. Over the same four clauses the
unit clause `a` is 1-provable but not absorbed, the case in which the simulation has to learn.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.Resolution.CDCL

open Cslib.Logic.PL Cslib.Algorithms.Lean.CDCL

variable {P : Trail → CNF ℕ → Clause ℕ → Prop}

private abbrev unit : CNF ℕ := [[(0, true)], [(1, true), (1, false)]]

-- No decision while a unit propagation applies, in particular not `¬a`.
example (l : Literal ℕ) : ¬ EagerStep P (.run [] unit) (.run [⟨l, true⟩] unit) := fun h => by
  generalize hS : (State.run [] unit : State) = S at h
  cases h with
  | decide _ hprop _ _ =>
    cases hS
    exact absurd (hprop [(0, true)] (by simp) (0, true) ⟨by simp, by simp⟩) (by simp [Trail.vars])

private abbrev blocked : CNF ℕ := [[(0, false)], [(1, true), (1, false)]]

private abbrev decided : Trail := [⟨(0, true), true⟩]

private theorem conflict : ¬ NoConflict blocked decided := fun h =>
  h [(0, false)] (by simp) (by decide)

-- No decision after a clause is false.
example (l : Literal ℕ) :
    ¬ EagerStep P (.run decided blocked) (.run (⟨l, true⟩ :: decided) blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | decide hconf _ _ _ =>
    cases hS
    exact conflict hconf

-- No unit propagation after a clause is false.
example (l : Literal ℕ) :
    ¬ EagerStep P (.run decided blocked) (.run (⟨l, false⟩ :: decided) blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | unitPropagate hconf _ _ _ =>
    cases hS
    exact conflict hconf
  | learn => simp [blocked] at hS

-- No restart after a clause is false.
example : ¬ EagerStep P (.run decided blocked) (.run [] blocked) := fun h => by
  generalize hS : (State.run decided blocked : State) = S at h
  cases h with
  | restart hconf =>
    cases hS
    exact conflict hconf

-- A literal falsified before the newest decision does not make a clause asserting.
example : ¬ IsAssertingClause blocked [⟨(1, true), true⟩, ⟨(0, true), true⟩] [(0, false)] :=
  fun h => by
    obtain ⟨u, hu, hnew, _⟩ := h.asserting.2
    obtain rfl := List.mem_singleton.1 hu
    exact hnew (by decide)

private abbrev square : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]]

private abbrev conflicting : Trail := [⟨(1, true), false⟩, ⟨(0, false), true⟩]

-- First-UIP analysis learns `a`, listed once for each of the two clauses resolved.
example : firstUIP conflicting square = [(0, true), (0, true)] := by decide

private theorem eager : EagerTrail square conflicting :=
  .implied (r := [(0, true), (1, true)])
    (.decision .nil (fun c hc hfalse => by
        have hne : ∀ c ∈ square, c ≠ [] := by decide
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c (hne c hc)
        simpa [Trail.lits] using hfalse x hx)
      (fun r hr l hl => by
        have hlen : ∀ r ∈ square, ∀ x ∈ r, ∃ y ∈ r, y ≠ x := by decide
        obtain ⟨y, hy, hne⟩ := hlen r hr l hl.1
        exact absurd (hl.2 y hy hne) (by simp [Trail.lits]))
      (by simp [Trail.vars]) (by decide))
    (by simp) ⟨by simp, by decide⟩ (by decide)

-- The learning step jumps back to level `0` and asserts `a`.
example : EagerStep (fun M F C => C = firstUIP M F) (.run conflicting square)
    (.run [⟨(0, true), false⟩] (firstUIP conflicting square :: square)) := by
  have hconf : ¬ NoConflict square conflicting := fun h =>
    h [(0, true), (1, false)] (by simp) (by decide)
  refine .learn (N := [⟨(1, true), false⟩]) (M₀ := []) (d := (0, false)) hconf rfl
    (isAssertingClause_firstUIP eager ⟨⟨(0, false), true⟩, by simp, rfl⟩ hconf) (by decide)
    (by decide) (by simp [Trail.vars]) fun N' d' M' h => by simp at h

-- From `¬a`, unit propagation derives both `b` and `¬b`.
example : OneProvable square [(0, true)] := by
  have ha : UnitDerives square [(0, false)] (0, false) := .assume (by simp)
  have hb (b : Bool) : UnitDerives square [(0, false)] (1, b) :=
    .propagate (r := [(0, true), (1, b)]) (by cases b <;> simp) (by simp) fun x hx hne => by
      obtain rfl : x = (0, true) := by simpa [hne] using hx
      exact ha
  exact .inr ⟨(1, true), hb true, hb false⟩

private theorem nothing_derived (l : Literal ℕ) : ¬ UnitDerives square [] l := fun h => by
  induction h with
  | assume h => simp at h
  | @propagate r l hr hl _ ih =>
    have hlen : ∀ r ∈ square, ∀ x ∈ r, ∃ y ∈ r, y ≠ x := by decide
    obtain ⟨y, hy, hne⟩ := hlen r hr l hl
    exact ih y hy hne

-- With nothing assumed there is no unit clause, so `a` is not absorbed at `a`.
example : ¬ AbsorbsAt square [(0, true)] (0, true) := by
  have h : negationsExcept [(0, true)] (0, true) = [] := by decide
  rw [AbsorbsAt, h]
  rintro ((⟨r, hr, h⟩ | ⟨l, h, _⟩) | h)
  · have hne : ∀ r ∈ square, r ≠ [] := by decide
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r (hne r hr)
    exact nothing_derived _ (h x hx)
  · exact nothing_derived _ h
  · exact nothing_derived _ h

end CslibFrontierTests.Logics.Propositional.Resolution.CDCL
