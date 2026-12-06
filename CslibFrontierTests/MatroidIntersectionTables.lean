/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Tables

/-!
# The physical exchange tables for two matroids

The first matroid has a loop at vertex zero and all other subsets avoiding zero are independent.
The second is free. Starting from vertex one, the full builder skips the forbidden insertion
and exchange and emits all four segments with their physical boundaries.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MatroidIntersectionTables

open Cslib.WordRAM Cslib.Algorithms.Lean.Matroid Cslib.Algorithms.WordRAM.MatroidIntersection

private def g : Fin 9 ↪ Fin 9 := Function.Embedding.refl _
private def noLoop : Code .standard 9 :=
  .seq (.op (.const 5 1)) (.seq (.op (.load 8 0)) (.op (.bin .sub 8 5 8)))
private def free : Code .standard 9 := .op (.const 8 1)
private def accepts (S : Finset (Fin 3)) : Bool := decide (0 ∉ S)
private def start : Data (5 + 9) :=
  ⟨![27, 27, 27, 27, 27, 2, 27, 27, 0, 1, 27, 3, 7, 27],
    fun a => if 2 ≤ a ∧ a < 5 then (if a = 3 then 1 else 0) else 27⟩
private def tables := exchTables accepts (fun _ => true) (List.finRange 3) ({1} : Finset (Fin 3))

private def b : Block := ⟨2, 3⟩

private theorem loopRoutine : IndepRoutine g 5 24 3 b accepts noLoop := by
  constructor
  intro S d _ hbase hm
  change Finset (Fin 3) at S
  let a := d.set 5 1
  let a' := a.set 8 (a.mem (a.regs 0))
  have h₁ : Exec 5 (Code.op (B := .standard) (.const 5 1)) d a 1 := Exec.const (by decide)
  have h₂ : Exec 5 (Code.op (B := .standard) (.load 8 0)) a a' 1 := Exec.load
  have hone : a'.regs 5 = 1 := by simp [a', a]
  have fit : Fits 5 (a'.regs 5 - a'.regs 8) := by
    rw [hone]
    exact (show Fits 5 1 by decide).of_le (Nat.sub_le ..)
  have h₃ := Exec.bin (x := a') (f := .sub) (d := (8 : Fin 9)) fit
  refine ⟨_, 3, h₁.seq (h₂.seq h₃), le_rfl, ?_, ?_, fun _ _ => rfl⟩
  · have hz := hm (0 : Fin 3)
    change d.regs 0 = 2 at hbase
    change d.mem 2 = (if (0 : Fin 3) ∈ S then 1 else 0) at hz
    change (a'.set 8 (a'.regs 5 - a'.regs 8)).regs 8 = (accepts S).toNat
    have val : a'.regs 8 = d.mem 2 := by simp [a', a, hbase]
    by_cases hI : (0 : Fin 3) ∈ S <;> simp [hone, val, hz, hI, accepts]
  · intro i h₅ h₈
    change (a'.set 8 (a'.regs 5 - a'.regs 8)).regs i = d.regs i
    simp [a', a, Function.update_of_ne h₈, Function.update_of_ne h₅]

private theorem freeRoutine : IndepRoutine g 5 24 1 b (fun _ => true) free := by
  constructor
  intro S d _ _ _
  exact ⟨d.set 8 1, 1, Exec.const (by decide), le_rfl, by change (d.set 8 1).regs 8 = 1; simp,
    fun i _ hi => Function.update_of_ne hi _ _, fun _ _ => rfl⟩

/-- The explicit bitmap and both callback contracts instantiate the full theorem. Its instruction
budget is 16 callback instructions plus 307 host instructions on this three-vertex example. -/
example : ∃ z, ExecWithin 5 (buildExchangeTables g noLoop free) start z 323 ∧ z.regs 4 = 16 := by
  have hb : start.Bounded 5 := by
    refine ⟨by decide, fun j => ?_⟩
    simp only [start]
    split <;> first | split <;> decide | decide
  obtain ⟨z, run, _, ends⟩ :=
    buildExchangeTables_exec g b accepts _ noLoop free loopRoutine freeRoutine
      ({1} : Finset (Fin 3)) start hb (by constructor <;> decide)
      (by unfold Block.Realizes; decide) (by decide) (by decide) (by decide)
  exact ⟨z, run.mono (by decide), congrFun ends 4⟩

private def result (n : ℕ) :=
  ((buildExchangeTables g noLoop free).eval 5 n (start.set 11 n)).map fun (z, t) =>
    (t, (List.finRange 5).map fun i => z.regs (Fin.castAdd 9 i),
      (List.range (z.regs 4 - z.regs 0)).map fun j => z.mem (z.regs 0 + j),
      [z.mem 1, z.mem 2, z.mem 3, z.mem 4, z.mem 6, z.mem (z.regs 4)])

/-- The four computed segments equal the solver's filtered arrays, all five boundary words
are written, and the bitmap and adjacent cells retain their initial values. -/
example : result 3 = some (245, [7, 8, 10, 12, 16],
    tables.sources.map Fin.val ++ tables.sinks.map Fin.val ++
      tables.arcs₁.flatMap (fun e => [e.1.val, e.2.val]) ++
      tables.arcs₂.flatMap (fun e => [e.1.val, e.2.val]), [27, 0, 1, 0, 27, 27]) := by
  decide +kernel

/-- All four empty loops terminate and write coincident delimiters without changing memory. -/
example : result 0 = some (17, [7, 7, 7, 7, 7], [], [27, 0, 1, 0, 27, 27]) := by decide +kernel

end CslibFrontierTests.MatroidIntersectionTables
