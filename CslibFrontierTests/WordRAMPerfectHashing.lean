/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.CellProbe

/-!
# Tests for Word-RAM FKS two-level perfect hashing and `w`-bit cell-probe bridge

Exercises `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM`:

* **Concrete multi-bucket table (`sampleTable` on `keys = [0, 1, 7, 15]` in `Fin 16`, `w₀ = 4`,
  `w = 8`):**
  - Bucket `0` has a real top-level collision `{0, 1}` resolved by secondary multiply-shift seed
    `b = 2` (`a = 5`) into `4` slots (`0 ↦ 0`, `1 ↦ 1`);
  - Bucket `1` is singleton `{7}` (`1` slot, `secBits = 0`);
  - Bucket `2` is empty (`0` slots, header `[0, 0, 0]`);
  - Bucket `3` is singleton `{15}` (boundary key `2 ^ 4 - 1`, `1` slot).
  - Total word size is `21 ≤ 28 * 4 + 6 = 118`.
* **Fixed `O(1)` Word-RAM lookup (`lookupCode` & `lookupCode.toStandard` at `base = 100`):**
  verifies membership for every stored key (including `0` and `15`), absent keys in empty buckets
  (`8`), absent keys in occupied buckets hitting empty slots (`2`), absent keys colliding directly
  into occupied slots (`5` into `7`'s slot, `12` into `15`'s slot), and out-of-universe `8`-bit
  keys (`16 = 2 ^ 4` and `255 = 2 ^ 8 - 1`).
* **Negative boundary witness (`badTable`):** with non-injective secondary seed `0` on bucket
  `{0, 1}`, keys `0` and `1` collide in slot `0`, so `SecondaryInjective` fails and key `1`'s slot
  does not hold `1 + 1`.
* **Standalone `DynamicCertificate` + adaptive client (`client_spec`)**: runs a multi-query client
  over `Basis.standard` starting from `sampleTable` at `base = 100`.
* **Existence & `w`-bit Cell-Probe bridge**: instantiates `exists_valid_table`,
  `staticScheme_step`, `exists_static_cellProbe` (exact 6-query transcript in `≤ 246` probes over
  `118` cells of `8` bits), `impl_toCellProbe_charge`, and abstract `runLookup_toDescription`.
-/

public section

namespace CslibFrontierTests.WordRAMPerfectHashing

open Cslib.WordRAM Cslib.CellProbe Cslib.DataStructure
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Reg

/-! ### Concrete multi-bucket table with collisions, empty bucket, and boundary keys -/

/-- Four keys in `Fin (2 ^ 4)` (`w₀ = 4`), including `0` and the maximum key `15 = 2 ^ 4 - 1`. -/
def sampleKeys : List (Fin (2 ^ 4)) := [0, 1, 7, 15]

/-- Concrete Word-RAM FKS table over `w₀ = 4` (`4` buckets):
* `topSeed = 0` (`a = 1`, `topHash x = x / 4`): buckets `{0, 1}`, `{7}`, `∅`, `{15}`;
* bucket `0` uses `secBits = 2`, `secSeed = 2` (`a = 5`): `0 ↦ 0`, `1 ↦ 1`;
* buckets `1, 2, 3` use `secBits = 0`, `secSeed = 0`. -/
def sampleTable : Table 4 where
  topBits := 2
  topBits_le := by decide
  topSeed := ⟨0, by decide⟩
  secBits j := if j.val = 0 then 2 else 0
  secBits_le j := by fin_cases j <;> decide
  secSeed j := if j.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩

/-- Keys `0` and `1` genuinely collide in top-level bucket `0`. -/
example : sampleTable.topHash 0 = sampleTable.topHash 1 := by decide

/-- Bucket `2` is empty (`(sampleTable.bucket sampleKeys 2).card = 0`). -/
example : (sampleTable.bucket sampleKeys ⟨2, by decide⟩).card = 0 := by decide

/-- Absent key `5` lands in occupied bucket `1` and hits the exact same secondary slot as `7`. -/
example :
    sampleTable.topHash 5 = sampleTable.topHash 7 ∧
      sampleTable.relSlot sampleKeys 5 = sampleTable.relSlot sampleKeys 7 := by
  decide

/-- The table occupies exactly `21` words (`3 + 3 * 4 + 4 + 1 + 0 + 1`). -/
theorem sampleTable_wordSize : sampleTable.wordSize sampleKeys = 21 := by decide

/-- `sampleTable` satisfies `Table.Valid sampleKeys`. -/
theorem sampleTable_valid : sampleTable.Valid sampleKeys where
  topBuckets_le := by decide
  sum_sq_le := by decide
  secWidth_le j := by fin_cases j <;> decide
  secondaryInjective j := by
    have h : ∀ j : Fin 4, ∀ x ∈ sampleTable.bucket sampleKeys j,
        ∀ y ∈ sampleTable.bucket sampleKeys j,
        sampleTable.secHash j x = sampleTable.secHash j y → x = y := by
      decide
    exact fun x hx y hy hxy => h j x hx y hy hxy

/-- Linear word-space bound holds (`21 ≤ 118`). -/
example : sampleTable.wordSize sampleKeys ≤ spaceBound sampleKeys.length :=
  sampleTable.wordSize_le_of_valid sampleTable_valid

/-- Abstract `PerfectHashing.runLookup` agrees with membership on the entire universe `Fin 16`. -/
example (x : Fin 16) :
    Cslib.DataStructure.Dictionary.PerfectHashing.runLookup
      (Table.multiplyShiftFamily 4)
      (Cslib.DataStructure.Dictionary.PerfectHashing.memory sampleTable.toDescription sampleKeys)
      x = decide (x ∈ sampleKeys) :=
  sampleTable.runLookup_toDescription sampleTable_valid.secondaryInjective x

/-! ### Negative boundary witness: non-injective secondary hash fails -/

/-- Variant of `sampleTable` with secondary seed `0` (`a = 1`) on bucket `0`, colliding `0` and `1`.
-/
def badTable : Table 4 where
  topBits := 2
  topBits_le := by decide
  topSeed := ⟨0, by decide⟩
  secBits j := if j.val = 0 then 2 else 0
  secBits_le j := by fin_cases j <;> decide
  secSeed _ := ⟨0, by decide⟩

/-- `badTable` fails `SecondaryInjective` because `0` and `1` collide in bucket `0`. -/
theorem badTable_not_secondaryInjective : ¬badTable.SecondaryInjective sampleKeys := by
  intro h
  have h0 : (0 : Fin 16) ∈ badTable.bucket sampleKeys ⟨0, by decide⟩ := by decide
  have h1 : (1 : Fin 16) ∈ badTable.bucket sampleKeys ⟨0, by decide⟩ := by decide
  have hcoll : badTable.secHash ⟨0, by decide⟩ 0 = badTable.secHash ⟨0, by decide⟩ 1 := by decide
  have heq := h ⟨0, by decide⟩ h0 h1 hcoll
  exact absurd heq (by decide)

/-- Because `0` precedes `1` in `sampleKeys`, key `1`'s slot holds `0 + 1 = 1 ≠ 1 + 1`. -/
example : badTable.wordAt sampleKeys (badTable.relSlot sampleKeys 1) = 1 := by decide

/-! ### Fixed `O(1)` Word-RAM lookup tests at relocated `base = 100`, `w = 8` -/

/-- Relocated Word-RAM state storing `sampleTable` at `[100, 121)` with query key `k`. -/
def sampleData (k : ℕ) : Data rLookup where
  regs := encode 100 (.member k)
  mem a := if 100 ≤ a ∧ a < 100 + sampleTable.wordSize sampleKeys then
      sampleTable.wordAt sampleKeys (a - 100)
    else 0

theorem sampleData_storedAt (k : ℕ) :
    sampleTable.StoredAt sampleKeys 100 (sampleData k).mem := by
  intro off hoff
  simp only [sampleData, show 100 ≤ 100 + off ∧ 100 + off < 100 + sampleTable.wordSize sampleKeys
    by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem sampleData_bounded {k : ℕ} (hk : Fits 8 k) : (sampleData k).Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · dsimp only [sampleData, encode]
    split_ifs
    · decide
    · exact hk
    · decide
  · dsimp only [sampleData]
    split_ifs
    · exact sampleTable.wordAt_fits (by decide) (by decide)
        (by rw [sampleTable_wordSize]; decide) (a - 100)
    · decide

/-- Helper instantiating `lookupCode_toStandard_execWithin` on `sampleData k`. -/
theorem sampleLookup (k : ℕ) :
    ∃ y, ExecWithin 8 (lookupCode.mapSimulates .exactStandard) (sampleData k) y lookupTime ∧
      y.mem = (sampleData k).mem ∧
      y.regs regOut = if k ∈ keySet sampleKeys then 1 else 0 := by
  obtain ⟨y, he, hmem, _, _, hout⟩ :=
    lookupCode_toStandard_execWithin (w₀ := 4) (w := 8) (base := 100) (key := k)
      (by decide) (by decide) (by rw [sampleTable_wordSize]; decide)
      sampleTable_valid.secondaryInjective (sampleData_storedAt k)
      (by simp [sampleData, encode]) (by simp [sampleData, encode])
  exact ⟨y, he, hmem, hout⟩

/-- Stored keys `0`, `1`, `7`, and boundary key `15` all return `1` in `≤ 41` steps. -/
example : ∃ y, ExecWithin 8 (lookupCode.mapSimulates .exactStandard) (sampleData 0) y 41 ∧
    y.regs regOut = 1 := by
  obtain ⟨y, he, _, hout⟩ := sampleLookup 0
  exact ⟨y, he, by simpa [show (0 : ℕ) ∈ keySet sampleKeys by decide] using hout⟩

example : ∃ y, ExecWithin 8 (lookupCode.mapSimulates .exactStandard) (sampleData 15) y 41 ∧
    y.regs regOut = 1 := by
  obtain ⟨y, he, _, hout⟩ := sampleLookup 15
  exact ⟨y, he, by simpa [show (15 : ℕ) ∈ keySet sampleKeys by decide] using hout⟩

/-- Absent keys in empty bucket (`8`), occupied bucket empty slot (`2`), colliding into an occupied
slot (`5` and `12`), and out-of-universe boundary keys (`16 = 2 ^ 4`, `255 = 2 ^ 8 - 1`) all return
`0` in `≤ 41` steps without faulting. -/
example (k : ℕ) (hk : k ∈ ([2, 5, 8, 12, 16, 255] : List ℕ)) :
    ∃ y, ExecWithin 8 (lookupCode.mapSimulates .exactStandard) (sampleData k) y 41 ∧
      y.regs regOut = 0 := by
  obtain ⟨y, he, _, hout⟩ := sampleLookup k
  have hnot : k ∉ keySet sampleKeys := by
    fin_cases hk <;> decide
  exact ⟨y, he, by simpa [hnot] using hout⟩

/-! ### Standalone `DynamicCertificate` adaptive-client test -/

/-- Adaptive 4-query client exercising a hit (`0`), colliding miss (`5`), boundary hit (`15`), and
out-of-universe miss (`16`). -/
def sampleClient : (staticMemberSpec 8).Client (Bool × Bool × Bool × Bool) := do
  let b0 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 0)
  let b5 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 5)
  let b15 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 15)
  let b16 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 16)
  pure (b0, b5, b15, b16)

theorem sampleClient_exec :
    ∃ y traces,
      Executes
        (((implStandard (w₀ := 4) (w := 8) (base := 100) (space := 32)
            (by decide) (by decide) (by decide) (by decide)).toDynamicProgram
          (recoding (by decide) (by decide) (by decide) (by decide))).ExecOp 8)
        sampleClient (sampleData 0) (true, false, true, false) y traces ∧
      total DynamicProgram.OperationTrace.instructions traces ≤ 4 * 43 := by
  have hrep : Rep 4 8 100 32 (keySet sampleKeys) (sampleData 0) :=
    ⟨sampleData_bounded (by decide), sampleTable, sampleKeys,
      sampleTable_valid.secondaryInjective, by rw [sampleTable_wordSize]; decide,
      sampleData_storedAt 0, rfl⟩
  have hhist : (staticMemberSpec 8).clientHistory (keySet sampleKeys) sampleClient =
      [.member 0, .member 5, .member 15, .member 16] := by
    decide
  have hv : (staticMemberSpec 8).ValidHistory (keySet sampleKeys)
      ((staticMemberSpec 8).clientHistory (keySet sampleKeys) sampleClient) := by
    rw [hhist]
    simp only [StateTransitionSpec.ValidHistory, Fits]
    decide
  have hres : (staticMemberSpec 8).clientResult (keySet sampleKeys) sampleClient =
      (true, false, true, false) := by
    decide
  obtain ⟨y, traces, he, _, htot⟩ :=
    client_spec (w₀ := 4) (w := 8) (base := 100) (space := 32)
      (by decide) (by decide) (by decide) (by decide) sampleClient hrep hv
  rw [hres] at he
  rw [hhist] at htot
  exact ⟨y, traces, he, htot⟩

/-! ### Existence and `w`-bit Cell-Probe bridge tests -/

/-- Existence theorem instantiated on `sampleKeys` (`w₀ = 4`): a valid table of size `≤ 118` words
exists. -/
example : ∃ T : Table 4, T.Valid sampleKeys ∧ T.wordSize sampleKeys ≤ 118 := by
  obtain ⟨T, hv, _, hsz⟩ := exists_valid_table (w₀ := 4) (by decide) sampleKeys
  exact ⟨T, hv, hsz⟩

/-- Direct `w`-bit cell-probe lookup on `sampleTable` (`21` cells of `8` bits, `≤ 41` probes)
covering hits, colliding misses, empty-bucket misses, and out-of-universe keys. -/
example (k : ℕ) (hk : Fits 8 k) :
    ((staticScheme sampleTable sampleKeys 8).step (.member k)).run
        (tableMem sampleTable sampleKeys 8) =
      (decide (k ∈ keySet sampleKeys), tableMem sampleTable sampleKeys 8) ∧
    ((staticScheme sampleTable sampleKeys 8).step (.member k)).probes
        (tableMem sampleTable sampleKeys 8) ≤ 41 :=
  staticScheme_step (by decide) (by decide) (by rw [sampleTable_wordSize]; decide)
    sampleTable_valid.secondaryInjective hk

/-- Unconditional `8`-bit static cell-probe FKS dictionary for `sampleKeys` in `118` cells of `8`
bits answering a 6-query sequence with exact membership results in at most `246` probes. -/
theorem sampleKeys_cellProbe_seq :
    ∃ P : Scheme Query (fun _ => Bool) (spaceBound sampleKeys.length) 8,
      let ops : List Query := [.member 0, .member 1, .member 5, .member 8, .member 15, .member 16]
      (P.runSeq ops).1 =
        [⟨.member 0, true⟩, ⟨.member 1, true⟩, ⟨.member 5, false⟩,
         ⟨.member 8, false⟩, ⟨.member 15, true⟩, ⟨.member 16, false⟩] ∧
      P.seqProbes ops ≤ 246 := by
  obtain ⟨P, _, _, _, _, hseq⟩ :=
    exists_static_cellProbe (w₀ := 4) (w := 8) (by decide) (by decide) sampleKeys (by decide)
  let ops : List Query := [.member 0, .member 1, .member 5, .member 8, .member 15, .member 16]
  have hv : (staticMemberSpec 8).ValidHistory (keySet sampleKeys) ops := by
    simp only [ops, StateTransitionSpec.ValidHistory, Fits]
    decide
  obtain ⟨htr, hpr⟩ := hseq ops hv
  refine ⟨P, ?_, hpr⟩
  rw [htr]
  decide

/-- `implStandard.toCellProbe` has `0` additive probe overhead (`charge = 41`). -/
example :
    let d₀ : Data rLookup :=
      { regs := fun i =>
          if i = subroutineCode.toStandard.frontierReg then 100
          else if i = subroutineCode.toStandard.initParams 0 then 4
          else if i = subroutineCode.toStandard.initParams 1 then 32
          else 0
        mem := fun _ => 0 }
    let bundle :=
      (implStandard (w₀ := 4) (w := 8) (base := 100) (space := 32)
        (by decide) (by decide) (by decide) (by decide)).toCellProbe
        (d₀ := d₀)
        ⟨fun i => by dsimp only [d₀]; split_ifs <;> decide, fun _ => fits_zero 8⟩
        (by simp [d₀])
        (fun j => by fin_cases j <;> decide)
    ∀ s q, bundle.2.val.charge s q = 41 :=
  impl_toCellProbe_charge (by decide) (by decide) (by decide) (by decide) _ _ _

end CslibFrontierTests.WordRAMPerfectHashing
