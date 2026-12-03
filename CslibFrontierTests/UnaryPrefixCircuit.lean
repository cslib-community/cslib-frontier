/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.UnaryPrefix

open Cslib.Circuits Cslib.Circuits.Boolean.UnaryPrefix

-- An absent slot consumes nothing, allowing a zero field to read the last delimiter.
example : ∃ c : Circuit (fullSignature 2 Bool) 13 1,
    ∃! mark, c.eval fullInterpretation
      (pack (n := 1) (s := 2) (fun _ => false)
        (fun i => if i = 0 then none else some 0) mark) 0 = true := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 1 2
  exact ⟨c, (hc _ _).2 (by decide)⟩

-- A delimiter missing from the input, and a field extending past the input, both reject.
example : ∃ c : Circuit (fullSignature 2 Bool) 8 1,
    (∀ mark, c.eval fullInterpretation
      (pack (n := 1) (s := 1) (fun _ => true) (fun _ => some 0) mark) 0 = false) ∧
    (∀ mark, c.eval fullInterpretation
      (pack (n := 1) (s := 1) (fun _ => true) (fun _ => some 1) mark) 0 = false) := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 1 1
  refine ⟨c, fun mark => ?_, fun mark => ?_⟩
  · apply Bool.eq_false_iff.mpr
    exact fun h => (by decide : ¬ [false] <+: [true]) ((hc _ _).1 ⟨mark, h⟩)
  · apply Bool.eq_false_iff.mpr
    exact fun h => (by decide : ¬ [true, false] <+: [true]) ((hc _ _).1 ⟨mark, h⟩)

-- Even with no slots, two simultaneous marks in the initial row are rejected.
example : ∃ c : Circuit (fullSignature 2 Bool) 2 1,
    c.eval fullInterpretation (fun _ => true) 0 = false := by
  let W : Wires 1 0 2 := ⟨fun _ => 0, Fin.elim0, fun _ j => j⟩
  obtain ⟨c, _, hc⟩ := exists_verifier W
  refine ⟨c, Bool.eq_false_iff.mpr fun h => ?_⟩
  obtain ⟨e, he, hm⟩ := (hc _ Fin.elim0 (fun i => i.elim0)).mp h
  have hbad : (1 : Fin 2) = 0 := ((hm 0 1).mp rfl).trans he.1
  exact (by decide : (1 : Fin 2) ≠ 0) hbad

-- An empty input still has cursor position zero, which an absent field preserves.
example : ∃ c : Circuit (fullSignature 2 Bool) 4 1,
    ∃! mark, c.eval fullInterpretation
      (pack (n := 0) (s := 1) Fin.elim0 (fun _ => none) mark) 0 = true := by
  obtain ⟨c, _, hc⟩ := exists_packed_verifier 0 1
  exact ⟨c, (hc _ _).2 (by decide)⟩
