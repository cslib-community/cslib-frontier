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

Exercises `Cslib.Turing.SingleTapeTM.computesInTimeAndSpace_toMultiTapeTM` on a concrete 1-state
`SingleTapeTM Bool` (both nonempty and empty inputs) and on a 3-symbol alphabet `Fin 3`.
-/

namespace CslibFrontierTests.Computability.Machines.Turing.SingleTape.MultiTapeSim

open Cslib.Turing Cslib.Turing.SingleTapeTM Relation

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
    cases b <;> simp [BiTape.mk₁]
  simpa using computesInTimeAndSpace_toMultiTapeTM tm id true hrel rfl hhead

/-- Empty-input witness for `toMultiTapeTM` (halting immediately on a blank head). -/
example :
    let tm : SingleTapeTM Bool :=
      { State := Unit
        stateFintype := inferInstance
        q₀ := ()
        tr := fun _ sym => (⟨sym, none⟩, none) }
    (toMultiTapeTM tm id true).ComputesInTimeAndSpace [] [false] 4 (trackCount Bool * 5) := by
  intro tm
  have hstep : tm.TransitionRelation (tm.initCfg ([].map id))
      ⟨none, Cslib.Turing.BiTape.mk₁ []⟩ := rfl
  have hrel : RelatesWithinSteps tm.TransitionRelation (tm.initCfg ([].map id))
      ⟨none, Cslib.Turing.BiTape.mk₁ []⟩ 1 :=
    ⟨1, le_rfl, .head _ _ _ _ hstep (.refl _)⟩
  have hhead : (⟨none, Cslib.Turing.BiTape.mk₁ []⟩ : tm.Cfg).BiTape.head = some true ↔
      false = true := by
    simp [BiTape.mk₁, BiTape.nil]
  simpa using computesInTimeAndSpace_toMultiTapeTM tm id true hrel rfl hhead

/-- Multi-symbol (`Fin 3`) witness exercising `toMultiTapeTM` binarization across tracks. -/
example (b : Bool) :
    let tm : SingleTapeTM (Fin 3) :=
      { State := Unit
        stateFintype := inferInstance
        q₀ := ()
        tr := fun _ sym => (⟨sym, none⟩, none) }
    let ι : Bool → Fin 3 := fun c => if c then 2 else 1
    (toMultiTapeTM tm ι 2).ComputesInTimeAndSpace [b] [b] 6 (trackCount (Fin 3) * 7) := by
  intro tm ι
  have hstep : tm.TransitionRelation (tm.initCfg ([b].map ι))
      ⟨none, Cslib.Turing.BiTape.mk₁ [ι b]⟩ := by
    change tm.step (tm.initCfg ([b].map ι)) = some ⟨none, Cslib.Turing.BiTape.mk₁ [ι b]⟩
    cases b <;> rfl
  have hrel : RelatesWithinSteps tm.TransitionRelation (tm.initCfg ([b].map ι))
      ⟨none, Cslib.Turing.BiTape.mk₁ [ι b]⟩ 1 :=
    ⟨1, le_rfl, .head _ _ _ _ hstep (.refl _)⟩
  have hhead : (⟨none, Cslib.Turing.BiTape.mk₁ [ι b]⟩ : tm.Cfg).BiTape.head = some 2 ↔
      b = true := by
    cases b <;> simp [ι, BiTape.mk₁]
  simpa using computesInTimeAndSpace_toMultiTapeTM tm ι 2 hrel rfl hhead

end CslibFrontierTests.Computability.Machines.Turing.SingleTape.MultiTapeSim
