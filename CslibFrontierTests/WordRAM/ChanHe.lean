/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Modulus
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Parameters
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Query
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Search
meta import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Search
import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalStack
import CslibFrontier.Computability.WordRAM.Compile
import Mathlib.Tactic.FinCases

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMChanHeModulus -/

section WordRAMChanHeModulusSection

/-! # Complete native two-prime modulus computations -/

namespace CslibFrontierTests.WordRAMChanHeModulus

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

private def input (n digits : ℕ) (values : ℕ → ℤ) : Data 64 :=
  ⟨fun i => if i.val = 28 ∨ i.val = 30 ∨ i.val = 32 then n
    else if i.val = 29 ∨ i.val = 31 ∨ i.val = 33 then 1
    else if i.val = 34 then 20 else if i.val = 35 then 30
    else if i.val = 40 then 2 else if i.val = 41 then 10
    else if i.val = 42 ∨ i.val = 59 then (if i.val = 42 then 1 else digits) else 71,
    fun a => if 1 ≤ a ∧ a < 1 + n then encode (values (a - 1))
      else if 10 ≤ a ∧ a ≤ 12 then (if a = 12 then 1 else 0) else 79⟩

-- Each execution includes two complete prime scans and three baseline counting calls.
attribute [local irreducible] Cslib.Program.Code.eval in
/-- Empty sets still compute the exact minimum/default specification, returning `2*2`. -/
example : (Code.eval 8 6 Modulus.program (input 0 1 (fun i => i))).map
    (fun yn => [yn.1.regs Modulus.first, yn.1.regs Modulus.output,
      yn.1.regs Modulus.digits, yn.1.mem 12]) = some [2, 4, 1, 1] := by decide +kernel

/-- A target word too small for the very first scalar setup is rejected. -/
example : (Code.eval 1 1 Modulus.program (input 0 1 (fun i => i))).map
    (fun yn => yn.1.regs Modulus.output) = none := by decide

/-- The native execution contract is admissible at every small array length, including all
fits, the complete bitmap, preserved input and injective enumeration. -/
example (n : Fin 3) : ∃ y,
    ExecWithin 10 Modulus.program (input n 1 (fun i => i)) y (714 * (n : ℕ) + 1111) ∧
      y.regs Modulus.output = 4 := by
  let x := input n 1 (fun i => i)
  have hn (j : Fin 3) : x.regs (CountCall.length j) = n := by fin_cases j <;> rfl
  have hs (j : Fin 3) : x.regs (CountCall.source j) = 1 := by fin_cases j <;> rfl
  have hN : (n : ℕ) ≤ 2 := by omega
  have hlimit : x.regs Search.limit = 2 := rfl
  obtain ⟨y, he, hr, hm, hp, hv⟩ := Modulus.exec (w := 8) x (fun _ i => (i : ℤ))
    (by change 2 ≤ 2; decide)
    (by change Cslib.GenericRAM.Signed.Fits 8 (4 : ℤ); decide)
    (by fin_cases n <;> decide) (by change 1 = (Nat.primesLE 2).card; decide)
    (by change 10 + (2 + 1) ≤ 20; decide)
    (by intro q hq; change q ≤ 2 at hq; fin_cases n <;> interval_cases q <;> decide)
    (by intro j i hi; rw [hn] at hi; have hi1 : i ≤ 1 := by omega
        interval_cases i <;> decide)
    (by intro j; rw [hs, hn]; change 1 + (n : ℕ) ≤ 20; omega)
    (by intro j; rw [hn]; change 20 + (n : ℕ) ≤ 30; omega)
    (by
      intro j i hi
      rw [hn] at hi
      rw [hs]
      change (if 1 ≤ 1 + i ∧ 1 + i < 1 + (n : ℕ) then encode ((1 + i - 1 : ℕ) : ℤ)
        else if 10 ≤ 1 + i ∧ 1 + i ≤ 12 then (if 1 + i = 12 then 1 else 0) else 79) = _
      simp only [show 1 ≤ 1 + i ∧ 1 + i < 1 + (n : ℕ) by omega,
        and_self, ↓reduceIte, show 1 + i - 1 = i by omega])
    (by intro j a _ b _ hab; change (a : ℤ) = (b : ℤ) at hab; exact_mod_cast hab)
  have hcost : Modulus.cost x = 714 * (n : ℕ) + 1111 := by
    simp only [Modulus.cost, Modulus.searchTime, hn, hlimit]
    omega
  refine ⟨y, by simpa only [hcost] using he, ?_⟩
  have hvalue : Cslib.Algorithms.ThreeSum.ChanHe.modulus (Nat.primesLE 2) 1
      ((Finset.range (n : ℕ)).image fun i : ℕ => (i : ℤ))
      ((Finset.range (n : ℕ)).image fun i : ℕ => (i : ℤ))
      ((Finset.range (n : ℕ)).image fun i : ℕ => (i : ℤ)) = 4 := by fin_cases n <;> decide
  simp only [hn] at hv
  exact hv.trans hvalue

/-- A zero divisor bound and negative colliding values reject the only prime twice. The full
native theorem returns the exact default product one, with admissible input and resource bounds. -/
example : ∃ y, ExecWithin 10 Modulus.program
      (input 2 0 (fun i => if i = 0 then -2 else 0)) y
      (Modulus.cost (input 2 0 (fun i => if i = 0 then -2 else 0))) ∧
    y.regs Modulus.first = 1 ∧ y.regs Modulus.output = 1 := by
  let values (i : ℕ) : ℤ := if i = 0 then -2 else 0
  let x := input 2 0 values
  have hn (j : Fin 3) : x.regs (CountCall.length j) = 2 := by fin_cases j <;> rfl
  obtain ⟨y, he, hr, hm, hp, hv⟩ := Modulus.exec (w := 8) x (fun _ => values)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro q hq; change q ≤ 2 at hq; interval_cases q <;> decide)
    (by intro j i hi; rw [hn] at hi; interval_cases i <;> decide)
    (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by intro j i hi; rw [hn] at hi; fin_cases j <;> interval_cases i <;> decide)
    (by
      intro j a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range, hn] at ha hb
      interval_cases a <;> interval_cases b <;> norm_num [values] at *)
  refine ⟨y, he, ?_, ?_⟩
  · have hvalue : Cslib.Algorithms.ThreeSum.ChanHe.firstP (Nat.primesLE 2) 0
        ((Finset.range 2).image values) ((Finset.range 2).image values)
        ((Finset.range 2).image values) = 1 := by decide
    simp only [hn] at hp
    exact hp.trans hvalue
  · have hvalue : Cslib.Algorithms.ThreeSum.ChanHe.modulus (Nat.primesLE 2) 0
        ((Finset.range 2).image values) ((Finset.range 2).image values)
        ((Finset.range 2).image values) = 1 := by decide
    simp only [hn] at hv
    exact hv.trans hvalue

end CslibFrontierTests.WordRAMChanHeModulus

end WordRAMChanHeModulusSection

/-! ## WordRAMChanHeParameters -/

namespace CslibFrontierTests.WordRAMChanHeParameters

/-!
# Executed boundary cases for native Chan–He parameters

The observations include all nine outputs, the instruction count, and input memory cells.
The generic run clients below discharge the actual input magnitude and width hypotheses.
-/

-- This module contains only private execution checks.

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Parameters

private def observe (κ : ℕ) (input : List ℤ) : Option (List ℕ × ℕ × List ℕ) :=
  ((program κ).eval 64 32 (Data.init (input.map Signed.encode))).map fun (x, t) =>
    ([x.regs len, x.regs magnitude, x.regs digits, x.regs height, x.regs fuel,
      x.regs want, x.regs primeBound, x.regs packedLen, x.regs padding], t,
      [x.mem 0, x.mem 1, x.mem 2])

-- Empty input, including the fixed exponent zero.
example : observe 0 [] = some ([0, 1, 3, 1, 1, 15, 192, 294912, 5], 83, [0, 0, 0]) := by
  decide

-- One position; the signed encoding of -1 remains in memory.
example : observe 0 [-1] = some ([1, 1, 3, 1, 1, 30, 372, 1107072, 5], 88, [1, 3, 0]) := by
  decide

-- Two positions at exponent zero: the ceiling logarithm and fuel increase.
example : observe 0 [-1, 1] =
    some ([2, 1, 3, 2, 4, 30, 372, 1107072, 5], 97, [2, 3, 2]) := by
  decide

-- Nonconstant polynomial magnitude, with both signed boundary values.
example : observe 1 [-4, 4] =
    some ([2, 4, 5, 2, 4, 50, 714, 4078368, 17], 110, [2, 9, 8]) := by
  decide

-- A native contract client, including all width/magnitude hypotheses and all memory framing.
example : ∃ y t, t ≤ 5 * Nat.sqrt 2 + 3400 * Nat.clog 2 4 ∧
    Runs 512 ((program 1).program packedLen) (State.init ([(-4 : ℤ), 4].map Signed.encode))
      ⟨(program 1).size, y⟩ t ∧ Output 2 4 y ∧
    y.mem = (Data.init ([(-4 : ℤ), 4].map Signed.encode) : Data 24).mem ∧ y.Bounded 512 := by
  apply runs_input (κ := 1) [(-4 : ℤ), 4] (by decide)
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> decide

-- The empty-input width remains positive and the final input-init theorem is satisfiable.
example : 0 < width 0 0 ∧ InputFits 512 (([] : List ℤ).map Signed.encode) := by
  constructor
  · decide
  · apply inputFits (κ := 0) [] (by decide)
    simp

end CslibFrontierTests.WordRAMChanHeParameters

/-! ## WordRAMChanHeQuery -/

section WordRAMChanHeQuerySection

/-! # Executed native three-set collision queries -/

namespace CslibFrontierTests.WordRAMChanHeQuery

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

private def input : Data 64 :=
  ⟨fun i => if i.val = 28 then 1 else if i.val = 29 then 1
    else if i.val = 30 then 2 else if i.val = 31 then 5
    else if i.val = 32 then 0 else if i.val = 33 then 10
    else if i.val = 34 then 20 else if i.val = 35 then 30
    else if i.val = 36 then encode 3 else if i.val = 42 then 3
    else if i.val = 44 then 0 else if i.val = 45 then 6
    else if i.val = 46 then 0 else if i.val = 52 then 0 else 71,
    fun a => if a = 1 then encode (-1) else if a = 2 then encode 0
      else if a = 3 then encode 1 else if a = 5 then encode (-5)
      else if a = 6 then encode (-2) else if a = 7 then encode 1
      else if a = 8 then encode 4 else if a = 10 then encode 0
      else if a = 11 then encode 3 else 79⟩

-- The three complete counting calls unfold all renamed loops and their register maps.
attribute [local irreducible] Cslib.Program.Code.eval in
/-- Arrays of lengths one, two and zero test setup/result copies and empty-array counting. -/
example : (Code.eval 8 3 CountTriple.program input).map
    (fun yn => [yn.1.regs (CountCall.result 0), yn.1.regs (CountCall.result 1),
      yn.1.regs (CountCall.result 2), yn.1.regs (40 : Fin 64), yn.1.mem 5]) =
        some [0, 2, 0, 71, encode (-5)] := by decide +kernel

-- The full query additionally reduces three scaled inequalities after the counting loops.
attribute [local irreducible] Cslib.Program.Code.eval in
/-- Equality at the scaled threshold is accepted, and caller controls and input are framed. -/
example : (Code.eval 8 3 Query.program input).map
    (fun yn => [yn.1.regs CollisionTest.good, yn.1.regs (40 : Fin 64), yn.1.mem 5]) =
      some [1, 71, encode (-5)] := by decide +kernel

-- This negative case executes the same complete native query with one smaller threshold.
attribute [local irreducible] Cslib.Program.Code.eval in
/-- A strict failure of one threshold rejects the three-set candidate. -/
example : (Code.eval 8 3 Query.program
    (input.set (CollisionTest.threshold 1) 5)).map (fun yn => yn.1.regs CollisionTest.good) =
      some 0 := by decide +kernel

end CslibFrontierTests.WordRAMChanHeQuery

end WordRAMChanHeQuerySection

/-! ## WordRAMChanHeSearch -/

section WordRAMChanHeSearchSection

/-! # Executed least-prime collision searches -/

namespace CslibFrontierTests.WordRAMChanHeSearch

open Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe
open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

private def emptyInput (m : ℕ) : Data 64 :=
  ⟨fun i => if i.val = 28 ∨ i.val = 30 ∨ i.val = 32 then 0
    else if i.val = 29 ∨ i.val = 31 ∨ i.val = 33 then 1
    else if i.val = 34 then 20 else if i.val = 35 then 30
    else if i.val = 40 then m else if i.val = 41 then 10
    else if i.val = 42 then 1 else if i.val = 43 then 1
    else if i.val = 44 ∨ i.val = 45 ∨ i.val = 46 then 0 else 71,
    fun a => if a = 12 ∨ a = 13 then 1 else 0⟩

/-- Zero candidates return the specified default, without running a collision query. -/
example : (Code.eval 8 2 Search.program (emptyInput 0)).map
    (fun yn => yn.1.regs Search.answer) = some 1 := by decide +kernel

/-- The nonprime boundary one still returns the default. -/
example : (Code.eval 8 3 Search.program (emptyInput 1)).map
    (fun yn => yn.1.regs Search.answer) = some 1 := by decide +kernel

/-- The first prime is accepted at three zero thresholds for three empty sets. -/
example : (Code.eval 8 4 Search.program (emptyInput 2)).map
    (fun yn => [yn.1.regs Search.answer, yn.1.regs Search.found, yn.1.mem 12]) =
      some [2, 1, 1] := by decide +kernel

/-- Later accepted primes cannot overwrite the minimum or rerun the collision query. -/
example : (Code.eval 8 5 Search.program (emptyInput 3)).map
    (fun yn => [yn.1.regs Search.answer, yn.1.regs CountCall.modulus]) =
      some [2, 4] := by decide +kernel

/-- The only prime fails because zero and two collide, so the answer is the default one. -/
example : (Code.eval 8 4 Search.program
    ⟨Function.update (emptyInput 2).regs (CountCall.length 0) 2,
      Function.update (emptyInput 2).mem 2 4⟩).map
    (fun yn => [yn.1.regs Search.answer, yn.1.regs Search.found]) =
      some [1, 0] := by decide +kernel

/-- The full execution contract has an admissible initialized instance, including every fit,
bitmap cell and input frame. -/
example : ∃ y, ExecWithin 8 Search.program (emptyInput 2) y (3 * 132 + 9) ∧
    y.regs Search.answer = 2 := by
  have hlen (j : Fin 3) : (emptyInput 2).regs (CountCall.length j) = 0 := by
    fin_cases j <;> decide
  have hcut (j : Fin 3) : (emptyInput 2).regs (CollisionTest.threshold j) = 0 := by
    fin_cases j <;> decide
  obtain ⟨y, he, hregs, hmem, ha⟩ := Search.exec (w := 6) (emptyInput 2) (fun _ _ => 0)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro q hq; change q ≤ 2 at hq; interval_cases q <;> decide)
    (by intros; decide)
    (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by decide) (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by intro j i hi; rw [hlen] at hi; omega)
    (by
      intro j a ha
      simp only [hlen, Finset.range_zero, Finset.coe_empty, Set.mem_empty_iff_false] at ha)
  refine ⟨y, he, ?_⟩
  simp only [hlen, hcut, Finset.range_zero, Finset.image_empty, coll, Finset.offDiag_empty,
    Finset.filter_empty, Finset.card_empty, Nat.zero_mul, Nat.le_refl, implies_true,
    Finset.filter_true] at ha
  have hselect : minOrOne (Nat.primesLE 2) = 2 := by decide
  change y.regs Search.answer = minOrOne (Nat.primesLE 2) at ha
  exact ha.trans hselect

private def laterInput : Data 64 :=
  ⟨Function.update (Function.update (emptyInput 3).regs (CountCall.length 0) 2) Search.factor 2,
    Function.update (emptyInput 3).mem 2 8⟩

private def laterValues (j : Fin 3) (i : ℕ) : ℤ := if j = 0 then if i = 0 then 0 else 4 else 0

-- Factor two queries moduli four and six. The first collides on {0,4}; the second does not.
-- The actual answer, accepted flag, encoded modulus and charged bound are all observed.
/-- info: true -/
#guard_msgs in
#eval decide ((Code.eval 8 8 Search.program laterInput).map (fun yn =>
  ([yn.1.regs Search.answer, yn.1.regs Search.found, yn.1.regs CountCall.modulus],
    decide (yn.2 ≤ 1049))) = some ([3, 1, 12], true))

-- The same nonempty factor-two case discharges every fit, array and bitmap premise of the
-- complete native execution theorem; its output witness is the actual executed state.
example : ∃ y, ExecWithin 8 Search.program laterInput y 1049 ∧ y.regs Search.answer = 3 := by
  obtain ⟨y, he, _, _, ha⟩ := Search.exec (w := 6) laterInput laterValues
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro q hq; change q ≤ 3 at hq; interval_cases q <;> decide)
    (by intro j i _; unfold laterValues; split <;> [(split <;> decide); decide])
    (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by decide) (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide) (by intro j; fin_cases j <;> decide)
    (by
      intro j i hi
      fin_cases j
      · have hi' : i < 2 := hi
        interval_cases i <;> decide
      · have hi' : i < 0 := hi
        omega
      · have hi' : i < 0 := hi
        omega)
    (by
      intro j i hi k hk he
      fin_cases j
      · have hi' : i < 2 := Finset.mem_range.mp hi
        have hk' : k < 2 := Finset.mem_range.mp hk
        interval_cases i <;> interval_cases k <;> simp [laterValues] at he ⊢
      · have hi' : i < 0 := Finset.mem_range.mp hi
        omega
      · have hi' : i < 0 := Finset.mem_range.mp hi
        omega)
  refine ⟨y, ?_, ha.trans (by decide)⟩
  convert he using 1
  decide

end CslibFrontierTests.WordRAMChanHeSearch

end WordRAMChanHeSearchSection

/-! ## WordRAMStackRecord -/

section WordRAMStackRecordSection

/-!
# Native fixed-record stack regressions

A two-word record is pushed above an existing stack tail into dirty reserved memory, then popped
into different registers. The tests exercise the traversal word stack's generic record
certificates, actual instruction counts, order and frame guarantees, the empty-record case, and
the native seven-word controller.
-/

namespace CslibFrontierTests.WordRAMStackRecord

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal (WordStack.Rep WordStack.pushRecord
  WordStack.popRecord WordStack.pushRecord_exec WordStack.popRecord_exec)

private def registers (i : Fin 9) : Fin 14 := ⟨2 + i.val, by omega⟩
private def source : Fin 2 → Fin 14 := ![0, 1]
private def target : Fin 2 → Fin 14 := ![11, 12]

private def dirty : Data 14 where
  regs := ![4, 7, 0, 0, 1, 8, 0, 0, 0, 0, 0, 99, 98, 13]
  mem a := if a = 8 then 3 else if a = 9 then 99 else if a = 10 then 98
    else if a = 12 then 77 else 0

private theorem dirty_rep : WordStack.Rep 7 8 3 [3] (dirty.comap registers) := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl, by decide, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro a
    dsimp [dirty, Data.comap]
    split_ifs <;> decide
  · intro i
    fin_cases i
    rfl

/-- Both generic certificates apply to concrete dirty memory and preserve the old stack tail.
The destination bank initially contains different words, and the external memory/register
sentinels are preserved by the certified frames. -/
example : ∃ y z, Exec 7 (WordStack.pushRecord registers source 0) dirty y 7 ∧
    Exec 7 (WordStack.popRecord registers target 0) y z 7 ∧
    WordStack.Rep 7 8 3 [3] (z.comap registers) ∧ z.regs 11 = 4 ∧ z.regs 12 = 7 ∧
    z.regs 13 = 13 ∧ z.mem 12 = 77 := by
  obtain ⟨y, hy, hry, hfy, hpy⟩ := WordStack.pushRecord_exec registers (by decide) source 0
    (by decide) dirty [3] (by decide) dirty_rep (by decide) (by decide)
  have hr : WordStack.Rep 7 8 3 (List.ofFn ![4, 7] ++ [3]) (y.comap registers) := hry
  obtain ⟨z, hz, hrz, hout, hfz, hpz⟩ := WordStack.popRecord_exec registers (by decide) target 0
    (by decide) (by decide) y [3] ![4, 7] (by decide) hr
  refine ⟨y, z, hy, hz, hrz, hout 0, hout 1, ?_, ?_⟩
  · exact (hpz 13 (by decide) (by decide)).trans (hpy 13 (by decide))
  · exact (hfz 12 (by decide)).trans (hfy 12 (by decide))

private def roundTrip : Code .standard 14 :=
  .seq (WordStack.pushRecord registers source 0) (WordStack.popRecord registers target 0)

-- Native interpretation confirms order, total body cost 14, the charged halt, and live tail size.
example : run 7 (roundTrip.program 11) 15 ⟨0, dirty⟩ = some (4, 15) ∧
    run 7 (roundTrip.program 12) 15 ⟨0, dirty⟩ = some (7, 15) ∧
    run 7 (roundTrip.program 4) 15 ⟨0, dirty⟩ = some (1, 15) ∧
    run 7 (roundTrip.program 11) 14 ⟨0, dirty⟩ = none := by
  decide

-- Popping leaves the written cells dirty, in reverse physical order above the preserved tail.
private def inspectPopped (address : ℕ) : Code .standard 14 :=
  .seq roundTrip (.seq (.op (.const 0 address)) (.op (.load 0 0)))

example : run 7 ((inspectPopped 9).program 0) 17 ⟨0, dirty⟩ = some (7, 17) ∧
    run 7 ((inspectPopped 10).program 0) 17 ⟨0, dirty⟩ = some (4, 17) := by
  decide

-- Empty records execute just their real self-copy; no minimum word width is hidden in it.
example (x : Data 14) :
    Exec 0 (WordStack.pushRecord registers (Fin.elim0 : Fin 0 → Fin 14) 0) x x 1 ∧
    Exec 0 (WordStack.popRecord registers (Fin.elim0 : Fin 0 → Fin 14) 0) x x 1 := by
  have h : Exec (B := .standard) 0 (.op (.copy (0 : Fin 14) 0)) x x 1 := Exec.copy_self
  exact ⟨h, h⟩

-- The same register may be pushed twice; pop restores both values to distinct destinations.
example : run 7 (((WordStack.pushRecord registers (fun _ : Fin 2 => 1) 0).seq
    (WordStack.popRecord registers target 0)).program 11) 15 ⟨0, dirty⟩ = some (7, 15) := by
  decide

end CslibFrontierTests.WordRAMStackRecord

end WordRAMStackRecordSection
