/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputCursor.SampleRegister

/-! The lookup's input register distinguishes both blanks from zero and samples an oversized
unmatched token with the same clock, while leaving an unrelated tape at its parked head. -/

namespace CslibFrontierTests.UniversalInputSampleRegister

open Turing MultiTapeTM MultiTapeTM.Universal MultiTapeTM.Universal.InputCursor

private def walk (dir : SignType) : Desc :=
  ⟨0, 0, [(⟨0, some 3, []⟩, ⟨dir, [], none, some 0⟩)]⟩

private abbrev registers : Fin 4 ↪ Fin 5 := Fin.castLEEmb (by decide)

private def entry (d : Desc) (x : List ℕ) (j : ℕ) (dirty : ℤ → Option Bool) (parked : ℤ) :
    Cfg 5 Bool Unit (eCursorInput (d, x)) :=
  ⟨none, ⟨physicalInputPos d x (run d x j).inputPos, physicalInputPos_lt d x _⟩,
    ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [], tapeOfList [], tapeOfList [], dirty],
    ![0, 0, 0, 0, parked], [true]⟩

private theorem lookup (d : Desc) (x : List ℕ) (j : ℕ) (dirty : ℤ → Option Bool) (parked : ℤ) :
    let cap := descLen d + 1
    let p := (run d x j).inputPos
    let c := entry d x j dirty parked
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary cap),
          tapeOfList (eObservation (observation x p cap)),
          tapeOfList (eSym ((inputSymbol x p).map (min cap))), tapeOfList [], dirty] }
      (14 * descLen d + 50) (14 * descLen d + 83) := by
  intro cap p c
  have h := runsBetween_sampleForLookup registers d x j c rfl
    (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  dsimp only at h
  refine ⟨h.1.trans ?_, h.2⟩
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
  fin_cases i <;> rfl

-- Crossing the matched token leaves the read-only head at an arbitrarily oversized token.
-- The capped symbol is stored separately from the left-end flag and the arbitrary dirty tape.
example (n : ℕ) (dirty : ℤ → Option Bool) (parked : ℤ) :
    let d := walk 1
    let cap := descLen d + 1
    let x := [3, cap + n + 1]
    let c := entry d x 1 dirty parked
    (run d x 2).state = none ∧
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary cap), tapeOfList (false :: eSym (some cap)),
        tapeOfList (eSym (some cap)), tapeOfList [], dirty] }
      (14 * descLen d + 50) (14 * descLen d + 83) := by
  intro d cap x c
  have hpos : (run d x 1).inputPos = 2 := rfl
  have hsym : inputSymbol x 2 = some (cap + n + 1) := rfl
  have hraw : (0 :: x)[2]? = some (cap + n + 1) := rfl
  have hclip : min (descLen d + 1) (cap + n + 1) = cap := Nat.min_eq_left (by omega)
  constructor
  · have hclipStep := stepWith_clip d (run d x 1) (inputSymbol x (run d x 1).inputPos)
      (descLen d + 1) (Nat.lt_succ_self _)
    rw [show (2 : ℕ) = 1 + 1 from rfl, run_succ, step_eq_stepWith, ← hclipStep, hpos, hsym,
      Option.map_some, hclip]
    rfl
  · have h := lookup d x 1 dirty parked
    dsimp only at h
    simpa only [hpos, hsym, eObservation_observation, hraw, Option.map_some, hclip,
      show decide ((2 : ℕ) = 0) = false from rfl, List.singleton_append] using h

-- A left blank has a true marker and a dummy zero, which the reader replaces with blank.
example :
    let d := walk (-1)
    let x := [3]
    let c := entry d x 1 (fun _ => some true) (-8)
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [true, true],
        tapeOfList [], tapeOfList [], fun _ => some true] }
      (14 * descLen d + 50) (14 * descLen d + 83) :=
  lookup (walk (-1)) [3] 1 (fun _ => some true) (-8)

-- The right blank and an actual zero share the ordinary marker and have different key fields.
example :
    let d := walk 1
    let c := entry d [3] 1 (fun _ => none) 6
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [false],
        tapeOfList [], tapeOfList [], fun _ => none] }
      (14 * descLen d + 50) (14 * descLen d + 83) :=
  lookup (walk 1) [3] 1 (fun _ => none) 6

example :
    let d := walk 1
    let c := entry d [0] 0 (fun _ => none) 6
    RunsBetween (sampleForLookup registers) c
      { c with workTapes := ![tapeOfList (encUnary (descLen d + 1)), tapeOfList [false, true],
        tapeOfList [true], tapeOfList [], fun _ => none] }
      (14 * descLen d + 50) (14 * descLen d + 83) :=
  lookup (walk 1) [0] 0 (fun _ => none) 6

end CslibFrontierTests.UniversalInputSampleRegister
