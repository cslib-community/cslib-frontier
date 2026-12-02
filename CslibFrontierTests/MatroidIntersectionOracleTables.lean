/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Enumerate

/-!
# Streaming accepted exchange queries on the Word RAM

The supplied one-instruction oracle reads the membership of vertex zero from the candidate
bitmap. Its answers change when that vertex is temporarily removed in an exchange row.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionOracleTables

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def bitmap : Block := ⟨2, 4⟩
private def readZero : Code .standard 9 := .op (.load 8 0)
private def accepts (S : Finset (Fin 4)) : Bool := decide (0 ∈ S)

private def initial (x : ℕ) : Data 9 :=
  ⟨![2, x, 0, 0, 1, 0, 4, 7, 0], fun a =>
    if 2 ≤ a ∧ a < 6 then (if a = 2 ∨ a = 4 then 1 else 0) else 15⟩

private def run (x : Option (Fin 4)) : Option (ℕ × List ℕ × List ℕ) :=
  ((scanOutside g x.isSome readZero).eval 4 4 (initial (x.elim 0 Fin.val))).map fun (d, t) =>
    (t, (List.range (d.regs 7 - 7)).map fun k => d.mem (7 + k),
      [d.mem 1, d.mem 2, d.mem 3, d.mem 4, d.mem 5, d.mem 6, d.mem (d.regs 7)])

/-- The loaded word supplies the correct answer for every represented candidate, and the supplied
routine leaves all caller memory and the seven protected control registers intact. -/
example : IndepRoutine g 4 15 1 bitmap accepts readZero := by
  constructor
  intro S d _ hbase hm
  change Finset (Fin 4) at S
  refine ⟨d.set 8 (d.mem (d.regs 0)), 1, Exec.load, le_rfl, ?_, ?_, fun _ _ => rfl⟩
  · change (d.set 8 (d.mem (d.regs 0))).regs 8 = (decide ((0 : Fin 4) ∈ S)).toNat
    have hz := hm (0 : Fin 4)
    change d.regs 0 = 2 at hbase
    change d.mem 2 = (if (0 : Fin 4) ∈ S then 1 else 0) at hz
    by_cases h : (0 : Fin 4) ∈ S <;> simp [hbase, hz, h]
  · exact fun i _ hi => Function.update_of_ne hi _ _

private def tables := exchTables accepts accepts (List.finRange 4) ({0, 2} : Finset (Fin 4))

/-- The two accepted source labels match the actual solver. The bitmap and both adjacent
sentinels retain their original values. -/
example : run none = some (48, tables.sources.map Fin.val, [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- Removing vertex zero makes both exchange candidates fail the actual routine. -/
example : run (some 0) = some (52, [], [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- The other inside vertex yields both pairs in the order of the solver's first arc table. -/
example : run (some 2) = some (60, tables.arcs₁.flatMap (fun e => [e.1.val, e.2.val]),
    [15, 1, 0, 1, 0, 15, 15]) := by decide

/-- A zero-length scan exits immediately. -/
example : ((scanOutside g false readZero).eval 4 0 ((initial 0).set 6 0)).map Prod.snd =
    some 2 := by decide

end CslibFrontierTests.MatroidIntersectionOracleTables
