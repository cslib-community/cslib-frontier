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

Exercises `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM` on boundary and non-vacuity
witnesses:

* **Concrete multi-bucket table (`sampleTable` on `keys = [0, 1, 7, 15]` in `Fin 16`, `w₀ = 4`,
  `w = 8`):**
  - Bucket `0` has a real top-level collision `{0, 1}` resolved by secondary multiply-shift seed
    `b = 2` (`a = 5`) into `4` slots (`0 ↦ 0`, `1 ↦ 1`);
  - Bucket `1` is singleton `{7}` (`1` slot, `secBits = 0`), with absent key `5` colliding into the
    same secondary slot;
  - Bucket `2` is empty (`0` slots, header `[0, 0, 0]`);
  - Bucket `3` is singleton `{15}` (boundary key `2 ^ 4 - 1`, `1` slot).
  - Total word size is `21 ≤ 28 * 4 + 6 = 118`.
* **Negative boundary witness (`badTable`):** with non-injective secondary seed `0` on bucket
  `{0, 1}`, keys `0` and `1` collide in slot `0`, so `SecondaryInjective` fails and key `1`'s slot
  holds `0 + 1 = 1 ≠ 1 + 1`.
* **Standalone `DynamicCertificate` + adaptive client (`sampleClient_exec`)**: runs a multi-query
  client over `Basis.standard` at relocated `base = 100` testing key `0`, colliding miss `5`,
  boundary key `15`, and out-of-universe key `16`.
* **Fixed table-independent `w`-bit Cell-Probe query algorithm (`sampleTable_cellProbe_fixedStep`,
  `exists_static_cellProbe_two_sets`)**: executes `staticStep` on `tableMem 32 sampleTable`, and
  instantiates `exists_static_cellProbe` with a single fixed `step` answering a 6-query sequence on
  two distinct stored sets (`sampleKeys` and `[2, 8]`) over `118` cells of `8` bits in `≤ 246`
  probes each.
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

/-! ### Standalone `DynamicCertificate` adaptive-client test at relocated `base = 100`, `w = 8` -/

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

/-! ### Fixed table-independent `w`-bit Cell-Probe query algorithm tests -/

/-- Concrete `staticScheme 32 sampleTable sampleKeys 8` executes the fixed `(32, 8)` query tree
`staticStep 32 8` on hits (`0`, `15`), empty-bucket miss (`8`), colliding miss (`5`), and
out-of-universe boundary (`16`, `255`) in `≤ 41` probes without modifying memory. -/
theorem sampleTable_cellProbe_fixedStep :
    let m := tableMem 32 sampleTable sampleKeys 8
    ((staticStep 32 8 (.member 0)).run m = (true, m) ∧
      (staticStep 32 8 (.member 0)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 5)).run m = (false, m) ∧
      (staticStep 32 8 (.member 5)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 8)).run m = (false, m) ∧
      (staticStep 32 8 (.member 8)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 15)).run m = (true, m) ∧
      (staticStep 32 8 (.member 15)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 16)).run m = (false, m) ∧
      (staticStep 32 8 (.member 16)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 255)).run m = (false, m) ∧
      (staticStep 32 8 (.member 255)).probes m ≤ 41) := by
  have hrun (k : ℕ) (hk : Fits 8 k) :=
    staticStep_run (space := 32) (T := sampleTable) (keys := sampleKeys) (w := 8)
      (by decide) (by decide) (by rw [sampleTable_wordSize]; decide) (by decide)
      sampleTable_valid.secondaryInjective hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show (0 : ℕ) ∈ keySet sampleKeys by decide] using hrun 0 (by decide)
  · simpa [show (5 : ℕ) ∉ keySet sampleKeys by decide] using hrun 5 (by decide)
  · simpa [show (8 : ℕ) ∉ keySet sampleKeys by decide] using hrun 8 (by decide)
  · simpa [show (15 : ℕ) ∈ keySet sampleKeys by decide] using hrun 15 (by decide)
  · simpa [show (16 : ℕ) ∉ keySet sampleKeys by decide] using hrun 16 (by decide)
  · simpa [show (255 : ℕ) ∉ keySet sampleKeys by decide] using hrun 255 (by decide)

/-- Non-degeneracy witness for `exists_static_cellProbe`: a **single fixed** query algorithm `step`
over `118` cells of `8` bits distinguishes two distinct stored sets (`sampleKeys = [0, 1, 7, 15]`
and `altKeys = [2, 8]`) solely via their preprocessed memories `init₁` and `init₂`, answering a
6-query sequence in `≤ 246` probes each. -/
theorem exists_static_cellProbe_two_sets :
    ∃ step : Query → ProbeTree (spaceBound 4) 8 Bool,
      ∃ init₁ init₂ : Mem (spaceBound 4) 8,
        let ops : List Query := [.member 0, .member 2, .member 5, .member 8, .member 15, .member 16]
        let P₁ : Scheme Query (fun _ => Bool) (spaceBound 4) 8 := ⟨init₁, step⟩
        let P₂ : Scheme Query (fun _ => Bool) (spaceBound 4) 8 := ⟨init₂, step⟩
        (P₁.runSeq ops).1 =
          [⟨.member 0, true⟩, ⟨.member 2, false⟩, ⟨.member 5, false⟩,
           ⟨.member 8, false⟩, ⟨.member 15, true⟩, ⟨.member 16, false⟩] ∧
        P₁.seqProbes ops ≤ 246 ∧
        (P₂.runSeq ops).1 =
          [⟨.member 0, false⟩, ⟨.member 2, true⟩, ⟨.member 5, false⟩,
           ⟨.member 8, true⟩, ⟨.member 15, false⟩, ⟨.member 16, false⟩] ∧
        P₂.seqProbes ops ≤ 246 := by
  obtain ⟨step, hstep⟩ := exists_static_cellProbe (n := 4) (w := 8) (by decide)
  let altKeys : List (Fin (2 ^ 4)) := [2, 8]
  obtain ⟨init₁, _, _, _, _, hseq₁⟩ := hstep (by decide) (by decide) sampleKeys (by decide)
  obtain ⟨init₂, _, _, _, _, hseq₂⟩ := hstep (by decide) (by decide) altKeys (by decide)
  let ops : List Query := [.member 0, .member 2, .member 5, .member 8, .member 15, .member 16]
  have hv₁ : (staticMemberSpec 8).ValidHistory (keySet sampleKeys) ops := by
    simp only [ops, StateTransitionSpec.ValidHistory, Fits]; decide
  have hv₂ : (staticMemberSpec 8).ValidHistory (keySet altKeys) ops := by
    simp only [ops, StateTransitionSpec.ValidHistory, Fits]; decide
  obtain ⟨htr₁, hpr₁⟩ := hseq₁ ops hv₁
  obtain ⟨htr₂, hpr₂⟩ := hseq₂ ops hv₂
  refine ⟨step, init₁, init₂, ?_, hpr₁, ?_, hpr₂⟩
  · rw [htr₁]; decide
  · rw [htr₂]; decide

end CslibFrontierTests.WordRAMPerfectHashing
