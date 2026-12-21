/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable.Values
public import CslibFrontier.Computability.WordRAM.Power
public import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.WordRAM.Power.Rename
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native box-table programs and shared geometry construction

Defines the fixed 64-register bank and structured Word-RAM routines for shared geometry,
per-tile value filling, callable box lookup, and complete initialized construction, and
verifies the shared geometry/catalogue stage (`digitScan`, `writeSlot`, `catalogueLoop`,
and `geometry`).

## Main definitions

* `BoxTable.geometry`: compute the shared directory and compact descriptor catalogue.
* `BoxTable.tile`: compute one compact signed value table from two encoded leaf arrays.
* `BoxTable.lookup`: read a valid raw cube's stored value after checking its digit form.
* `BoxTable.program`: complete initialized-input constructor for one tile.

## Main results

* `BoxTable.exec_inspect`: digit scan computing population and highest-star stride.
* `BoxTable.exec_catalogueLoop`: catalogue pass writing every directory and record slot.
* `BoxTable.exec_geometry`: complete shared geometry stage preserving outside memory.

## References

This shared directory and compact native catalogue is an original alternative to the
per-tile trie in [AlmanWilliams2026, Section 4.3].
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable

open Cslib.WordRAM

section

/-- A fixed bank containing the existing nine-register signed-arithmetic workspace. -/
abbrev registers : ℕ := 64

namespace Reg

/-- Original depth. -/
abbrev levels : Fin registers := 9
/-- Original inner-level count. -/
abbrev inner : Fin registers := 10
/-- Original order threshold. -/
abbrev threshold : Fin registers := 11
/-- Computed maximum combined P0/star count. -/
abbrev height : Fin registers := 12
/-- Computed encoding length, ten to the depth. -/
abbrev span : Fin registers := 13
/-- Shared directory base. -/
abbrev directory : Fin registers := 14
/-- Three-word catalogue base. -/
abbrev records : Fin registers := 15
/-- Compact signed value-table base. -/
abbrev values : Fin registers := 16
/-- Left canonical signed encoding-array base. -/
abbrev arrayA : Fin registers := 17
/-- Right canonical signed encoding-array base. -/
abbrev arrayB : Fin registers := 18
/-- Number of directory slots. -/
abbrev slots : Fin registers := 19
/-- Current directory slot. -/
abbrev slot : Fin registers := 20
/-- Number of emitted catalogue records. -/
abbrev count : Fin registers := 21
/-- Star count of the current record. -/
abbrev stars : Fin registers := 22
/-- Completed leaf code of the current record. -/
abbrev completion : Fin registers := 23
/-- Unprocessed decimal suffix. -/
abbrev suffix : Fin registers := 24
/-- Current level in a digit scan. -/
abbrev level : Fin registers := 25
/-- P0 population of the processed prefix. -/
abbrev population : Fin registers := 26
/-- Place value of the current level. -/
abbrev power : Fin registers := 27
/-- Place value of the highest star, or zero when there are no stars. -/
abbrev starPower : Fin registers := 28
/-- Raw digit temporary. -/
abbrev digit : Fin registers := 29
/-- Load/store address temporary. -/
abbrev address : Fin registers := 30
/-- Scalar arithmetic temporary. -/
abbrev temporary : Fin registers := 31
/-- Constant one. -/
abbrev one : Fin registers := 32
/-- Constant ten. -/
abbrev ten : Fin registers := 33
/-- Constant nine, the P0 digit. -/
abbrev nine : Fin registers := 34
/-- Constant three, the catalogue record width. -/
abbrev three : Fin registers := 35
/-- Current compact record index. -/
abbrev current : Fin registers := 36
/-- Canonical signed partial sum. -/
abbrev accumulator : Fin registers := 37
/-- Current replacement term, from zero through nine. -/
abbrev term : Fin registers := 38
/-- Completed leaf code after replacing the highest star. -/
abbrev childCode : Fin registers := 39
/-- Child's shared directory slot. -/
abbrev childSlot : Fin registers := 40
/-- Child's compact value-table index, initially stored with offset one. -/
abbrev childRank : Fin registers := 41
/-- Constant zero outside the signed workspace. -/
abbrev nil : Fin registers := 42
/-- Input pointer to a raw cube's digits for lookup. -/
abbrev cube : Fin registers := 43
/-- Lookup-invalid flag. -/
abbrev invalid : Fin registers := 44
/-- A fixed P0 term has already appeared below this level. -/
abbrev fixedSeen : Fin registers := 45
/-- Lookup-found flag. -/
abbrev found : Fin registers := 46
/-- Lookup's canonical signed returned value. -/
abbrev answer : Fin registers := 47

end Reg

open Reg

/-- Initialize every reused scalar constant explicitly. -/
@[expose] def constants : Code .standard registers := ram[
  nil ← #0; one ← #1; ten ← #10; nine ← #9; three ← #3 ]

/-- Reuse the existing power routine without introducing a second exponentiation loop. -/
@[expose] def powerRegisters : Fin 5 → Fin registers := ![span, level, ten, levels, one]

/-- Count a P0 digit and remember precisely the requested occurrence's place value. -/
@[expose] def countDigit : Code .standard registers := ram[
  digit ← suffix % ten; suffix ← suffix / ten;
  if digit = nine then [
    Reg.population ← Reg.population + one;
    if Reg.population = stars then [ starPower ← power ] else [ temporary ← temporary ]
  ] else [ temporary ← temporary ];
  power ← power * ten; level ← level + one ]

/-- Initialize a scan from the current raw directory slot. -/
@[expose] def inspectSetup : Code .standard registers := ram[
  stars ← slot / span; completion ← slot % span; suffix ← completion;
  level ← #0; Reg.population ← #0; power ← #1; starPower ← #0 ]

/-- Complete one actual digit scan; the loop is over the original depth. -/
@[expose] def inspect : Code .standard registers :=
  .seq inspectSetup (.loop (.lt level levels) countDigit)

/-- Write one compact record and its offset-one directory entry. -/
@[expose] def emit : Code .standard registers := ram[
  temporary ← count + one; *address ← temporary;
  address ← count * three; address ← records + address; *address ← completion;
  address ← address + one; *address ← stars;
  address ← address + one; *address ← starPower;
  count ← count + one ]

/-- Assign one directory slot and emit a compact record when both tests succeed. -/
@[expose] def writeSlot : Code .standard registers := ram[
  address ← directory + slot; *address ← nil;
  if height < Reg.population then [ temporary ← temporary ] else [
    if Reg.population < stars then [ temporary ← temporary ] else [ ⟪emit⟫ ] ];
  slot ← slot + one ]

/-- Every directory slot is assigned, including slots rejected by either population test. -/
@[expose] def catalogueStep : Code .standard registers := .seq inspect writeSlot

/-- Compute the slot range and initialize the actual compact count. -/
@[expose] def geometrySetup : Code .standard registers := ram[
  height ← inner - threshold; slots ← height + one; slots ← slots * span;
  records ← directory + slots; slot ← #0; count ← #0 ]

/-- Place the value table immediately after the actual compact records. -/
@[expose] def geometryFinish : Code .standard registers := ram[
  temporary ← count * three; values ← records + temporary ]

/-- Compute the shared geometry, returning its actual compact count and value-table base. -/
@[expose] def geometry : Code .standard registers :=
  .seq constants <| .seq (Power.program.rename powerRegisters) <|
    .seq geometrySetup <| .seq (.loop (.lt slot slots) catalogueStep) geometryFinish

/-- Load the three actual catalogue words. -/
@[expose] def loadRecord : Code .standard registers := ram[
  address ← current * three; address ← records + address; completion ← *address;
  address ← address + one; stars ← *address;
  address ← address + one; starPower ← *address ]

/-- Read both encoded leaf operands from their actual array positions. -/
@[expose] def leafLoad : Code .standard registers := ram[
  address ← arrayA + completion; Signed.left ← *address;
  address ← arrayB + completion; Signed.right ← *address ]

/-- Retain the actual signed arithmetic result outside its scratch bank. -/
@[expose] def leafFinish : Code .standard registers := ram[ accumulator ← Signed.result ]

/-- Multiply the two encoded words of a fully fixed cube. -/
@[expose] def leafProduct : Code .standard registers :=
  .seq leafLoad (.seq Signed.multiply leafFinish)

/-- Compute a child's directory index and load its already written signed value. -/
@[expose] def childLoad : Code .standard registers := ram[
  temporary ← nine - term; temporary ← temporary * starPower;
  Reg.childCode ← completion - temporary;
  Reg.childSlot ← stars - one; Reg.childSlot ← Reg.childSlot * span;
  Reg.childSlot ← Reg.childSlot + Reg.childCode;
  address ← directory + Reg.childSlot; childRank ← *address; childRank ← childRank - one;
  address ← values + childRank; Signed.right ← *address; Signed.left ← accumulator ]

/-- Save the signed partial sum and advance the actual ten-child loop. -/
@[expose] def childFinish : Code .standard registers := ram[
  accumulator ← Signed.result; term ← term + one ]

/-- Compute one child's actual directory index, read its stored value, and add it. -/
@[expose] def addChild : Code .standard registers :=
  .seq childLoad (.seq Signed.add childFinish)

/-- Reset the accumulator and term counter before the ten-child loop. -/
@[expose] def childrenStart : Code .standard registers := ram[
  accumulator ← #0; term ← #0 ]

/-- Accumulate all ten earlier child values. -/
@[expose] def children : Code .standard registers :=
  .seq childrenStart (.loop (.lt term ten) addChild)

/-- Evaluate a leaf product or the sum of its ten earlier children. -/
@[expose] def tileValue : Code .standard registers :=
  .branch (.eq stars nil) leafProduct children

/-- Store the completed signed value and advance its compact index. -/
@[expose] def tileStore : Code .standard registers := ram[
  address ← values + current; *address ← accumulator; current ← current + one ]

/-- Evaluate one compact box and store it before advancing the compact index. -/
@[expose] def tileStep : Code .standard registers :=
  .seq loadRecord (.seq tileValue tileStore)

/-- Initialize every per-tile scalar that is read before being written. -/
@[expose] def tileSetup : Code .standard registers := ram[ ⟪constants⟫; current ← #0 ]

/-- Fill exactly one compact value table, reusing the shared geometry. -/
@[expose] def tile : Code .standard registers :=
  .seq tileSetup (.loop (.lt current count) tileStep)

/-- Read one cube digit, rejecting out-of-alphabet and star-after-fixed-P0 forms. -/
@[expose] def lookupDigit : Code .standard registers := ram[
  address ← cube + level; digit ← *address;
  if ten < digit then [ invalid ← #1; digit ← #0 ] else [ temporary ← temporary ];
  if digit = ten then [
    if nil < fixedSeen then [ invalid ← #1 ] else [ temporary ← temporary ];
    stars ← stars + one; Reg.population ← Reg.population + one; digit ← nine
  ] else [
    if digit = nine then [ fixedSeen ← #1; Reg.population ← Reg.population + one ]
    else [ temporary ← temporary ] ];
  temporary ← digit * power; completion ← completion + temporary;
  power ← power * ten; level ← level + one ]

/-- Initialize the raw lookup prefix and both returned flags explicitly. -/
@[expose] def lookupSetup : Code .standard registers := ram[
  ⟪constants⟫; level ← #0; stars ← #0; Reg.population ← #0; fixedSeen ← #0;
  invalid ← #0; completion ← #0; power ← #1; found ← #0; answer ← #0 ]

/-- Validate the completed population and read the actual compact-table word. -/
@[expose] def lookupFinish : Code .standard registers := ram[
  if height < Reg.population then [ invalid ← #1 ] else [ temporary ← temporary ];
  if invalid = nil then [
    Reg.childSlot ← stars * span; Reg.childSlot ← Reg.childSlot + completion;
    address ← directory + Reg.childSlot; childRank ← *address;
    if childRank = nil then [ temporary ← temporary ] else [
      childRank ← childRank - one; address ← values + childRank;
      answer ← *address; found ← #1 ]
  ] else [ temporary ← temporary ] ]

/-- Read the actual table entry for a valid canonical cube; return raw found and signed answer. -/
@[expose] def lookup : Code .standard registers :=
  .seq lookupSetup (.seq (.loop (.lt level levels) lookupDigit) lookupFinish)

/-- Read the three original scalar input headers. -/
@[expose] def inputHeaders : Code .standard registers := ram[
  address ← #1; levels ← *address; address ← #2; inner ← *address;
  address ← #3; threshold ← *address ]

/-- Locate both leaf arrays and the shared directory after the original input. -/
@[expose] def inputPointers : Code .standard registers := ram[
  arrayA ← #4; arrayB ← arrayA + span; directory ← arrayB + span ]

/-- Original scalar headers followed by both leaf arrays; address zero is State.init's header. -/
@[expose] def loadInput : Code .standard registers :=
  .seq inputHeaders (.seq constants (.seq (Power.program.rename powerRegisters) inputPointers))

/-- Complete one-tile constructor, retaining separate shared-geometry and per-tile routines. -/
@[expose] def program : Code .standard registers := ram[
  ⟪loadInput⟫; ⟪geometry⟫; ⟪tile⟫ ]

end

/-- Registers changed by a native digit step. -/
@[expose] def DigitLocal (i : Fin registers) : Prop :=
  i = Reg.digit ∨ i = Reg.suffix ∨ i = Reg.population ∨ i = Reg.starPower ∨
    i = Reg.power ∨ i = Reg.level ∨ i = Reg.temporary

instance (i : Fin registers) : Decidable (DigitLocal i) :=
  inferInstanceAs (Decidable (i = Reg.digit ∨ i = Reg.suffix ∨ i = Reg.population ∨
    i = Reg.starPower ∨ i = Reg.power ∨ i = Reg.level ∨ i = Reg.temporary))

/-- One charged step of the real native scan, with its original-input-derived fits. -/
theorem exec_countDigit {w L c e k : ℕ} (x : Data registers) (hk : k < L)
    (h10 : x.regs Reg.ten = 10) (h9 : x.regs Reg.nine = 9)
    (h1 : x.regs Reg.one = 1) (he : x.regs Reg.stars = e)
    (hl : x.regs Reg.level = k) (hq : x.regs Reg.suffix = c / 10 ^ k)
    (hp : x.regs Reg.population = population c k)
    (hpow : x.regs Reg.power = 10 ^ k)
    (hs : x.regs Reg.starPower = starStride c e k)
    (hfit : Fits w (c + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w countDigit x y 9 ∧ y.regs Reg.level = k + 1 ∧
      y.regs Reg.suffix = c / 10 ^ (k + 1) ∧
      y.regs Reg.population = population c (k + 1) ∧
      y.regs Reg.power = 10 ^ (k + 1) ∧
      y.regs Reg.starPower = starStride c e (k + 1) ∧ y.mem = x.mem ∧
      (∀ i, ¬DigitLocal i → y.regs i = x.regs i) := by
  have hp0 := population_le c k
  have hdm : c / 10 ^ k % 10 < 10 := Nat.mod_lt _ (by decide)
  have hdiv : c / 10 ^ k / 10 ≤ c := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hpowle : 10 ^ (k + 1) ≤ 10 ^ L :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hk)
  have hpow10 : 10 ^ k * 10 = 10 ^ (k + 1) := (pow_succ 10 k).symm
  have hpowq : c / 10 ^ k / 10 = c / 10 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  suffices ∃ y, ExecWithin w countDigit x y 9 ∧ y.regs Reg.level = k + 1 ∧
      y.regs Reg.suffix = c / 10 ^ (k + 1) ∧
      y.regs Reg.population = population c (k + 1) ∧
      y.regs Reg.power = 10 ^ (k + 1) ∧
      y.regs Reg.starPower = starStride c e (k + 1) ∧ y.mem = x.mem by
    obtain ⟨y, hy, hl', hq', hp', hpow', hs', hm'⟩ := this
    exact ⟨y, hy, hl', hq', hp', hpow', hs', hm',
      fun i hi => hy.regs_eq (by unfold DigitLocal at hi; decide +revert)⟩
  wram_exec [countDigit, *]
  · rename_i hd
    wram_simp [population_succ, starStride, digitAt, hd, hc, hpowq, hpow10]
  · rename_i hd
    wram_simp [population_succ, starStride, digitAt, hd, hc, hs, hpowq, hpow10]
  · wram_simp [population_succ, starStride, digitAt, hc, hs, hp, hpowq, hpow10, false_and]

/-- Registers changed by the scan, including its descriptor initialization. -/
@[expose] def InspectLocal (i : Fin registers) : Prop :=
  DigitLocal i ∨ i = Reg.stars ∨ i = Reg.completion

instance (i : Fin registers) : Decidable (InspectLocal i) :=
  inferInstanceAs (Decidable (DigitLocal i ∨ i = Reg.stars ∨ i = Reg.completion))

/-- The complete digit loop computes the population and highest-star stride from a raw slot. -/
theorem exec_inspect {w L s : ℕ} (x : Data registers)
    (hL : x.regs Reg.levels = L) (hT : x.regs Reg.span = 10 ^ L)
    (hslot : x.regs Reg.slot = s) (h1 : x.regs Reg.one = 1)
    (h10 : x.regs Reg.ten = 10) (h9 : x.regs Reg.nine = 9)
    (hfit : Fits w (s + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w inspect x y (11 * L + 9) ∧
      y.regs Reg.stars = s / 10 ^ L ∧ y.regs Reg.completion = s % 10 ^ L ∧
      y.regs Reg.population = population (s % 10 ^ L) L ∧
      y.regs Reg.starPower = starStride (s % 10 ^ L) (s / 10 ^ L) L ∧
      y.mem = x.mem ∧ (∀ i, ¬InspectLocal i → y.regs i = x.regs i) := by
  let e := s / 10 ^ L
  let c := s % 10 ^ L
  have hc : c ≤ s := Nat.mod_le _ _
  have he : e ≤ s := Nat.div_le_self _ _
  suffices ∃ y, ExecWithin w inspect x y (11 * L + 9) ∧
      y.regs Reg.stars = e ∧ y.regs Reg.completion = c ∧
      y.regs Reg.population = population c L ∧
      y.regs Reg.starPower = starStride c e L ∧ y.mem = x.mem by
    obtain ⟨y, hy, hs', hc', hp', hsp', hm'⟩ := this
    exact ⟨y, hy, hs', hc', hp', hsp', hm',
      fun i hi => hy.regs_eq (by unfold InspectLocal DigitLocal at hi; decide +revert)⟩
  let P (j : ℕ) (y : Data registers) : Prop :=
    y.regs Reg.suffix = c / 10 ^ j ∧ y.regs Reg.population = population c j ∧
      y.regs Reg.power = 10 ^ j ∧ y.regs Reg.starPower = starStride c e j ∧ y.mem = x.mem
  wram_exec [inspect, inspectSetup, *]
  wram_loop_count P limit L cost 9 [hL]
  · simp [population_zero, starStride, c]
  · intro k hk v m hkl ⟨hq, hp, hpow, hstar, hm⟩
    refine WP.of_spec (exec_countDigit (c := c) (e := e) _ hk (by wram_simp [h10])
      (by wram_simp [h9]) (by wram_simp [h1]) (by wram_simp [e]) (by wram_simp [hkl])
      (by wram_simp [hq]) (by wram_simp [hp]) (by wram_simp [hpow]) (by wram_simp [hstar])
      (by fits)) ?_
    rintro z ⟨hzl, hzq, hzp, hzpow, hzs, hzm, -⟩
    exact ⟨le_rfl, hzl, hzq, hzp, hzpow, hzs, hzm.trans (by wram_simp [hm])⟩
  · rintro v m - ⟨-, hpop, -, hstar, hm⟩
    exact ⟨by omega, by wram_simp [e], by wram_simp [c], hpop, hstar, hm⟩

/-- Scalar registers changed by the native stores and counter updates. -/
@[expose] def WriteLocal (i : Fin registers) : Prop :=
  i = Reg.address ∨ i = Reg.temporary ∨ i = Reg.count ∨ i = Reg.slot

instance (i : Fin registers) : Decidable (WriteLocal i) :=
  inferInstanceAs (Decidable (i = Reg.address ∨ i = Reg.temporary ∨
    i = Reg.count ∨ i = Reg.slot))

/-- Execute the exact stores after the actual digit scan. -/
theorem exec_writeSlot {w L H D R s : ℕ} (x : Data registers)
    (hd : x.regs Reg.directory = D) (hr : x.regs Reg.records = R)
    (hs : x.regs Reg.slot = s) (hh : x.regs Reg.height = H)
    (hc : x.regs Reg.count = Nat.count (Eligible L H) s)
    (hcode : x.regs Reg.completion = recordCode L s)
    (he : x.regs Reg.stars = recordStars L s)
    (hp : x.regs Reg.population = population (recordCode L s) L)
    (hstride : x.regs Reg.starPower = recordStride L s)
    (h1 : x.regs Reg.one = 1) (h3 : x.regs Reg.three = 3) (h0 : x.regs Reg.nil = 0)
    (hfit : Fits w (D + R + 6 * (s + 1) + 12)) :
    ∃ y, ExecWithin w writeSlot x y 17 ∧
      y.mem = catalogueWrite L H D R s x.mem ∧ y.regs Reg.slot = s + 1 ∧
      y.regs Reg.count = Nat.count (Eligible L H) (s + 1) ∧
      (∀ i, ¬WriteLocal i → y.regs i = x.regs i) := by
  have hcnt := hc
  have hrc : Nat.count (Eligible L H) s ≤ s := Nat.count_le _
  suffices ∃ y, ExecWithin w writeSlot x y 17 ∧
      y.mem = catalogueWrite L H D R s x.mem ∧ y.regs Reg.slot = s + 1 ∧
      y.regs Reg.count = Nat.count (Eligible L H) (s + 1) by
    obtain ⟨y, hy, hm, hs', hc'⟩ := this
    exact ⟨y, hy, hm, hs', hc', fun i hi => hy.regs_eq (by unfold WriteLocal at hi; decide +revert)⟩
  wram_exec [writeSlot, emit, *]
  · have hv : ¬Eligible L H s := fun h => (Nat.not_lt_of_ge h.2) hc
    wram_simp [catalogueWrite, hv, directoryWord, hcnt, Nat.count_succ_eq_count hv]
  · rename_i hlarge
    have hv : ¬Eligible L H s := fun h => (Nat.not_lt_of_ge h.1) hc
    wram_simp [catalogueWrite, hv, directoryWord, hcnt, Nat.count_succ_eq_count hv]
  · rename_i hlarge
    have hv : Eligible L H s := ⟨Nat.le_of_not_lt hc, Nat.le_of_not_lt hlarge⟩
    have hm3 : Nat.count (Eligible L H) s * 3 = 3 * Nat.count (Eligible L H) s :=
      Nat.mul_comm _ _
    refine ⟨?_, by wram_simp, by wram_simp [hcnt, Nat.count_succ_eq_succ_count hv]⟩
    simp only [Data.set_mem, Data.write_mem, catalogueWrite, hv, directoryWord, ↓reduceIte,
      Function.update_idem, hm3, Nat.add_assoc]

/-- Persistent scalar contents used by the native catalogue loop, with no run or cost fields. -/
structure CatalogueParameters (L H D R : ℕ) (x : Data registers) : Prop where
  /-- Original depth. -/
  levels : x.regs Reg.levels = L
  /-- Computed P0/star limit. -/
  height : x.regs Reg.height = H
  /-- Computed decimal capacity. -/
  span : x.regs Reg.span = 10 ^ L
  /-- Caller directory base. -/
  directory : x.regs Reg.directory = D
  /-- Computed compact-record base. -/
  records : x.regs Reg.records = R
  /-- Computed complete slot count. -/
  slots : x.regs Reg.slots = (H + 1) * 10 ^ L
  /-- Scalar one. -/
  one : x.regs Reg.one = 1
  /-- Scalar radix. -/
  ten : x.regs Reg.ten = 10
  /-- Scalar P0 digit. -/
  nine : x.regs Reg.nine = 9
  /-- Scalar record width. -/
  three : x.regs Reg.three = 3
  /-- Scalar zero outside signed arithmetic. -/
  nil : x.regs Reg.nil = 0

/-- Scalar registers changed by a complete catalogue iteration. -/
@[expose] def CatalogueLocal (i : Fin registers) : Prop := InspectLocal i ∨ WriteLocal i

instance (i : Fin registers) : Decidable (CatalogueLocal i) :=
  inferInstanceAs (Decidable (InspectLocal i ∨ WriteLocal i))

/-- Compose the complete native digit scan with the real compact stores. -/
theorem exec_catalogueStep {w L H D R s : ℕ} (x : Data registers)
    (hx : CatalogueParameters L H D R x) (hs : x.regs Reg.slot = s)
    (hc : x.regs Reg.count = Nat.count (Eligible L H) s)
    (hslt : s < (H + 1) * 10 ^ L)
    (hfit : Fits w (D + R + 6 * ((H + 1) * 10 ^ L) + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w catalogueStep x y (11 * L + 26) ∧
      y.mem = catalogueWrite L H D R s x.mem ∧ y.regs Reg.slot = s + 1 ∧
      y.regs Reg.count = Nat.count (Eligible L H) (s + 1) ∧
      CatalogueParameters L H D R y ∧
      (∀ i, ¬CatalogueLocal i → y.regs i = x.regs i) := by
  refine WP.exists_execWithin ?_
  unfold catalogueStep
  wram_call (exec_inspect x ..) [hx.levels, hx.span, hx.one, hx.ten, hx.nine]
    with u ⟨he, hcode, hpop, hstride, hmem, hframe⟩
  wram_call (exec_writeSlot u ..) [hx.height, hx.directory, hx.records, hx.one, hx.three, hx.nil]
    with y ⟨hym, hys, hyc, hyf⟩
  exact ⟨by omega, hmem ▸ hym, hys, hyc, by regs_frame,
    fun i hi => (hyf i (mt Or.inr hi)).trans (hframe i (mt Or.inl hi))⟩

/-- The actual scan fills every directory word and emits every eligible compact record once. -/
theorem exec_catalogueLoop {w L H D R : ℕ} (x : Data registers)
    (hx : CatalogueParameters L H D R x)
    (hslot : x.regs Reg.slot = 0) (hcount : x.regs Reg.count = 0)
    (hsep : D + (H + 1) * 10 ^ L ≤ R)
    (hfit : Fits w (D + R + 6 * ((H + 1) * 10 ^ L) + 10 ^ L + L + 12)) :
    ∃ y, ExecWithin w (.loop (.lt Reg.slot Reg.slots) catalogueStep) x y
        ((11 * L + 28) * ((H + 1) * 10 ^ L) + 2) ∧
      CatalogueParameters L H D R y ∧ y.regs Reg.slot = (H + 1) * 10 ^ L ∧
      y.regs Reg.count = Nat.count (Eligible L H) ((H + 1) * 10 ^ L) ∧
      CataloguePrefix L H D R ((H + 1) * 10 ^ L) x.mem y.mem := by
  let S := (H + 1) * 10 ^ L
  let P (j : ℕ) (y : Data registers) : Prop :=
    CatalogueParameters L H D R y ∧
      y.regs Reg.count = Nat.count (Eligible L H) j ∧
      CataloguePrefix L H D R j x.mem y.mem
  wram_loop_count P limit S cost (11 * L + 26) [hslot, hx.slots]
  · exact ⟨hx, by simp [hcount], CataloguePrefix.zero L H D R x.mem⟩
  · intro s hlt v m hs ⟨hp, hc, hprefix⟩
    refine WP.of_spec (exec_catalogueStep _ hp (by wram_simp [hs]) (by wram_simp [hc]) hlt hfit) ?_
    rintro z ⟨hzm, hzs, hzc, hzp, -⟩
    exact ⟨le_rfl, hzs, hzp, hzc, by simpa only [hzm, Data.havoc_mem] using hprefix.step hlt hsep⟩
  · rintro v m hdone ⟨hp, hc, hprefix⟩
    exact ⟨by dsimp only [S]; nlinarith, hp, hdone, hc, hprefix⟩

private theorem powerRegisters_injective : Function.Injective powerRegisters := by decide

/-- The existing power routine computes the actual native span with unchanged memory. -/
theorem exec_span {w L : ℕ} (x : Data registers)
    (hL : x.regs Reg.levels = L) (h10 : x.regs Reg.ten = 10)
    (hfit : Fits w (10 ^ L + L + 2)) :
    ∃ y, ExecWithin w (Power.program.rename powerRegisters) x y (4 * L + 5) ∧
      y.regs Reg.span = 10 ^ L ∧ y.regs Reg.one = 1 ∧ y.mem = x.mem ∧
      (∀ i, i ≠ Reg.span → i ≠ Reg.level → i ≠ Reg.one → y.regs i = x.regs i) := by
  obtain ⟨y, he, hv, _, ho, hm, _, _, -⟩ :=
    Power.exec_rename powerRegisters powerRegisters_injective 10 L (by decide) x h10 hL hfit
  exact ⟨y, he, hv, ho, hm, fun _ hv' hc ho' =>
    he.regs_eq (Power.preserves_rename powerRegisters hv' hc ho')⟩

/-- Explicit scalar initialization, also valid when every old temporary is dirty. -/
theorem exec_constants {w : ℕ} (x : Data registers) (hfit : Fits w 10) :
    ∃ y, ExecWithin w constants x y 5 ∧ y.regs Reg.nil = 0 ∧
      y.regs Reg.one = 1 ∧ y.regs Reg.ten = 10 ∧ y.regs Reg.nine = 9 ∧
      y.regs Reg.three = 3 ∧ y.mem = x.mem ∧
      (∀ i, i ≠ Reg.nil → i ≠ Reg.one → i ≠ Reg.ten → i ≠ Reg.nine →
        i ≠ Reg.three → y.regs i = x.regs i) := by
  suffices ∃ y, ExecWithin w constants x y 5 ∧ y.regs Reg.nil = 0 ∧
      y.regs Reg.one = 1 ∧ y.regs Reg.ten = 10 ∧ y.regs Reg.nine = 9 ∧
      y.regs Reg.three = 3 ∧ y.mem = x.mem by
    obtain ⟨y, he, h0, h1, h10, h9, h3, hm⟩ := this
    refine ⟨y, he, h0, h1, h10, h9, h3, hm, fun i hi0 hi1 hi10 hi9 hi3 =>
      he.regs_eq (by simp [constants, Code.Preserves, Op.dest,
        Ne.symm hi0, Ne.symm hi1, Ne.symm hi10, Ne.symm hi9, Ne.symm hi3])⟩
  wram_exec [constants]
  wram_simp

/-- Actual extent setup and its complete persistent parameter readback. -/
theorem exec_geometrySetup {w L m t D : ℕ} (x : Data registers)
    (hL : x.regs Reg.levels = L) (hm : x.regs Reg.inner = m)
    (ht : x.regs Reg.threshold = t) (hD : x.regs Reg.directory = D)
    (hT : x.regs Reg.span = 10 ^ L) (h1 : x.regs Reg.one = 1)
    (h10 : x.regs Reg.ten = 10) (h9 : x.regs Reg.nine = 9)
    (h3 : x.regs Reg.three = 3) (h0 : x.regs Reg.nil = 0)
    (hfit : Fits w (D + (m - t + 1) * 10 ^ L + m + 12)) :
    ∃ y, ExecWithin w geometrySetup x y 6 ∧
      CatalogueParameters L (m - t) D (D + (m - t + 1) * 10 ^ L) y ∧
      y.regs Reg.slot = 0 ∧ y.regs Reg.count = 0 ∧ y.mem = x.mem := by
  have h1le : m - t + 1 ≤ (m - t + 1) * 10 ^ L :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  wram_exec * [geometrySetup]
  exact ⟨by constructor <;> wram_simp [*], by wram_simp, by wram_simp, by wram_simp⟩

/-- Actual shared setup, including all digit scans and descriptor writes. -/
theorem exec_geometry {w L m t D : ℕ} (x : Data registers)
    (hL : x.regs Reg.levels = L) (hm : x.regs Reg.inner = m)
    (ht : x.regs Reg.threshold = t) (hD : x.regs Reg.directory = D)
    (hfit : Fits w (D + (D + (m - t + 1) * 10 ^ L) +
      6 * ((m - t + 1) * 10 ^ L) + 10 ^ L + L + m + 12)) :
    ∃ y, ExecWithin w geometry x y
        (4 * L + 20 + (11 * L + 28) * ((m - t + 1) * 10 ^ L)) ∧
      CatalogueParameters L (m - t) D (D + (m - t + 1) * 10 ^ L) y ∧
      y.regs Reg.count = (Cslib.Algorithms.MatrixMultiplication.Schonhage.boxes L m t).card ∧
      y.regs Reg.values = D + (m - t + 1) * 10 ^ L +
        3 * (Cslib.Algorithms.MatrixMultiplication.Schonhage.boxes L m t).card ∧
      CataloguePrefix L (m - t) D (D + (m - t + 1) * 10 ^ L)
        ((m - t + 1) * 10 ^ L) x.mem y.mem := by
  have hS : Nat.count (Eligible L (m - t)) ((m - t + 1) * 10 ^ L) ≤ (m - t + 1) * 10 ^ L :=
    Nat.count_le _
  have hB := count_eligible_eq_card_boxes L m t
  refine WP.exists_execWithin ?_
  unfold geometry geometryFinish
  wram_call (exec_constants x (hfit.of_le ((by decide : 10 ≤ 12).trans (Nat.le_add_left _ _))))
    with a ⟨a0, a1, a10, a9, a3, am, af⟩
  wram_call (exec_span a (by regs_frame) a10 (by fits))
    with b ⟨bT, b1, bm, bf⟩
  wram_call (exec_geometrySetup b (by regs_frame) (by regs_frame) (by regs_frame)
    (by regs_frame) bT b1 (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
    (by fits)) with c ⟨cp, cs, cc, cm⟩
  wram_call (exec_catalogueLoop c cp cs cc (Nat.le_refl _) (by fits))
    with d ⟨dp, _, dc, dmem⟩
  have dr : d.regs Reg.records = D + (m - t + 1) * 10 ^ L := dp.records
  have d3 : d.regs Reg.three = 3 := dp.three
  wram_exec [*]
  refine ⟨by regs_frame, by wram_simp [dc, hB], ?_, ?_⟩
  · wram_simp [hB]; omega
  · simpa only [Data.set_mem, cm, bm, am] using dmem

end Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BoxTable
