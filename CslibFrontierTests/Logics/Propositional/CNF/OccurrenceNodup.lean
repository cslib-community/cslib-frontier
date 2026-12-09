/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CNF.OccurrenceNodup

/-!
# Tests for `CslibFrontier.Logics.Propositional.CNF.OccurrenceNodup`

Concrete witnesses exercising `Cslib.Logic.PL.OccurrenceNodup.nodup_occurrences` on:
* the empty formula `([] : CNF ℕ)` and formulas of empty clauses `([[], []] : CNF ℕ)`;
* formulas with repeated identical literals and repeated identical clauses;
* `Bool`, `String`, and `ULift.{1} ℕ` instantiations confirming `{V : Type*}` implicit binder
  ergonomics and `.idxOf_getElem` / `.getElem_inj_iff` dot-notation compatibility;
* `#print axioms` audit verifying standard axioms only.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.CNF.OccurrenceNodup

open Cslib.Logic.PL

example : occurrences ([] : CNF ℕ) = [] := rfl

example : (occurrences ([] : CNF ℕ)).Nodup :=
  OccurrenceNodup.nodup_occurrences []

example : occurrences ([[], []] : CNF ℕ) = [] := rfl

example : (occurrences ([[], []] : CNF ℕ)).Nodup :=
  OccurrenceNodup.nodup_occurrences [[], []]

private def repeatedNat : CNF ℕ := [[(0, true), (0, true)], [(0, true)]]

example : occurrences repeatedNat =
    [⟨0, 0, (0, true)⟩, ⟨0, 1, (0, true)⟩, ⟨1, 0, (0, true)⟩] := rfl

example : (occurrences repeatedNat).Nodup :=
  OccurrenceNodup.nodup_occurrences repeatedNat

example :
    (occurrences repeatedNat).idxOf ((occurrences repeatedNat)[1]'(by decide)) = 1 :=
  (OccurrenceNodup.nodup_occurrences repeatedNat).idxOf_getElem 1 (by decide)

example :
    ((occurrences repeatedNat)[0]'(by decide)) ≠
      ((occurrences repeatedNat)[2]'(by decide)) := fun h => by
  have := (OccurrenceNodup.nodup_occurrences repeatedNat).getElem_inj_iff.mp h
  omega

private def repeatedBool : CNF Bool := [[(true, false), (true, false)], [(true, false)]]

example :
    (occurrences repeatedBool).Nodup ∧
    (occurrences repeatedBool).idxOf ((occurrences repeatedBool)[2]'(by decide)) = 2 :=
  ⟨OccurrenceNodup.nodup_occurrences repeatedBool,
   (OccurrenceNodup.nodup_occurrences repeatedBool).idxOf_getElem 2 (by decide)⟩

private def repeatedString : CNF String := [[("x", true), ("x", true)], [("x", true)]]

example :
    (occurrences repeatedString).Nodup ∧
    ((occurrences repeatedString)[0]'(by decide)) ≠
      ((occurrences repeatedString)[1]'(by decide)) :=
  ⟨OccurrenceNodup.nodup_occurrences repeatedString, fun h => by
    have := (OccurrenceNodup.nodup_occurrences repeatedString).getElem_inj_iff.mp h
    omega⟩

private def repeatedULift : CNF (ULift.{1} ℕ) :=
  [[(ULift.up 0, true), (ULift.up 0, true)], [(ULift.up 0, true)]]

example : (occurrences repeatedULift).Nodup :=
  OccurrenceNodup.nodup_occurrences repeatedULift

/--
info: 'Cslib.Logic.PL.OccurrenceNodup.nodup_occurrences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.PL.OccurrenceNodup.nodup_occurrences

end CslibFrontierTests.Logics.Propositional.CNF.OccurrenceNodup
