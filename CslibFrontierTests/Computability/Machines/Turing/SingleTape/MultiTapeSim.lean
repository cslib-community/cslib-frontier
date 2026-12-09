/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.SingleTape.MultiTapeSim

/-!
# Checked Witnesses for `MultiTapeSim`

Exercises the three machine-level bridges in
`CslibFrontier.Computability.Machines.Turing.SingleTape.MultiTapeSim`:

1. `Turing.MultiTapeTM.computesInTimeAndSpace_palindromeTM` on `[]`, `[true, false, true]`, and
   `[true, false]`.
2. `Cslib.Turing.SingleTapeTM.decidesByHead_ofMultiTapeTM` applied to `palindromeTM` on both a
   palindrome and a non-palindrome.
3. `Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM` on a concrete 1-state
   `SingleTapeTM Bool` as well as round-trip simulation of `ofMultiTapeTM palindromeTM`.
-/

namespace CslibFrontierTests.Computability.Machines.Turing.SingleTape.MultiTapeSim

open Cslib.Turing Cslib.Turing.SingleTapeTM Relation Turing.MultiTapeTM

example : palindromeTM.ComputesInTimeAndSpace [] [true] 4 5 := by
  simpa [List.Palindrome.nil] using computesInTimeAndSpace_palindromeTM []

example : palindromeTM.ComputesInTimeAndSpace [true, false, true] [true] 13 14 := by
  have hpal : ([true, false, true] : List Bool).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; rfl
  simpa [hpal] using computesInTimeAndSpace_palindromeTM [true, false, true]

example : palindromeTM.ComputesInTimeAndSpace [true, false] [false] 10 11 := by
  have hnp : ¬ ([true, false] : List Bool).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; decide
  simpa [hnp] using computesInTimeAndSpace_palindromeTM [true, false]

example :
    ∃ c : (ofMultiTapeTM palindromeTM).Cfg,
      RelatesWithinSteps (ofMultiTapeTM palindromeTM).TransitionRelation
        ((ofMultiTapeTM palindromeTM).initCfg ([true, false, true].map SimSym.raw)) c
        (25 * (3 + 13 + 1) ^ 2) ∧
      c.state = none ∧ c.BiTape.head = some (.ans true) := by
  have hpal : ([true, false, true] : List Bool).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; rfl
  have h := computesInTimeAndSpace_palindromeTM [true, false, true]
  rw [decide_eq_true hpal] at h
  obtain ⟨c, hrel, hcs, hhead⟩ := decidesByHead_ofMultiTapeTM palindromeTM h.1 h.2.1
  exact ⟨c, hrel, hcs, hhead.mpr rfl⟩

example :
    ∃ c : (ofMultiTapeTM palindromeTM).Cfg,
      RelatesWithinSteps (ofMultiTapeTM palindromeTM).TransitionRelation
        ((ofMultiTapeTM palindromeTM).initCfg ([true, false].map SimSym.raw)) c
        (25 * (2 + 10 + 1) ^ 2) ∧
      c.state = none ∧ c.BiTape.head ≠ some (.ans true) := by
  have hnp : ¬ ([true, false] : List Bool).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; decide
  have h := computesInTimeAndSpace_palindromeTM [true, false]
  rw [decide_eq_false hnp] at h
  obtain ⟨c, hrel, hcs, hhead⟩ := decidesByHead_ofMultiTapeTM palindromeTM h.1 h.2.1
  exact ⟨c, hrel, hcs, fun heq => Bool.false_ne_true (hhead.mp heq)⟩

/-- Round-trip `MultiTapeTM -> SingleTapeTM -> MultiTapeTM` witness on `[true, false, true]`. -/
example :
    let tm₁ := ofMultiTapeTM palindromeTM
    let T₁ := 25 * (3 + 13 + 1) ^ 2
    let T₂ := 2 * 3 + T₁ + 3
    (toMultiTapeTM tm₁ SimSym.raw (.ans true)).ComputesInTimeAndSpace
      [true, false, true] [true] T₂ (trackCount (SimSym 1) * (T₂ + 1)) := by
  have hpal : ([true, false, true] : List Bool).Palindrome := by
    rw [List.Palindrome.iff_reverse_eq]; rfl
  have h := computesInTimeAndSpace_palindromeTM [true, false, true]
  rw [decide_eq_true hpal] at h
  obtain ⟨c, hrel, hcs, hhead⟩ := decidesByHead_ofMultiTapeTM palindromeTM h.1 h.2.1
  exact computesInTimeAndSpace_toMultiTapeTM (ofMultiTapeTM palindromeTM) SimSym.raw (.ans true)
    hrel hcs hhead

/-- Concrete 1-state `SingleTapeTM Bool` halting in 1 step and preserving the first symbol. -/
example (b : Bool) :
    let tm : SingleTapeTM Bool :=
      { State := Unit
        stateFintype := inferInstance
        q₀ := ()
        tr := fun _ sym => (⟨sym, none⟩, none) }
    (toMultiTapeTM tm id true).ComputesInTimeAndSpace [b] [b] 6 (trackCount Bool * 7) := by
  intro tm
  have hstep : tm.TransitionRelation (tm.initCfg ([b].map id))
      ⟨none, Cslib.Turing.BiTape.mk₁ [b]⟩ := by
    change tm.step (tm.initCfg ([b].map id)) = some ⟨none, Cslib.Turing.BiTape.mk₁ [b]⟩
    cases b <;> rfl
  have hrel : RelatesWithinSteps tm.TransitionRelation (tm.initCfg ([b].map id))
      ⟨none, Cslib.Turing.BiTape.mk₁ [b]⟩ 1 :=
    ⟨1, le_rfl, .head _ _ _ _ hstep (.refl _)⟩
  have hhead : (⟨none, Cslib.Turing.BiTape.mk₁ [b]⟩ : tm.Cfg).BiTape.head = some true ↔
      b = true := by
    cases b <;> simp
  simpa using computesInTimeAndSpace_toMultiTapeTM tm id true hrel rfl hhead

end CslibFrontierTests.Computability.Machines.Turing.SingleTape.MultiTapeSim
