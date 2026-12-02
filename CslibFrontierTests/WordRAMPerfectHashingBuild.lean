/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Build

/-!
# Tests for the Charged Randomized Word-RAM FKS Table Builder

Exercises `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildHelpers` and `Build` on
concrete deterministic, collision/overflow boundary, and end-to-end randomized build-then-lookup
witnesses:

* **Overflow-safe `checkSumSqCode` boundary (`checkSumSq_overflow_guard_w4`):** at word width
  `w = 4` (`2 ^ 4 = 16`), with `n = 3` (`4 * n = 12 < 16`) and bucket count `4` (`4 ^ 2 = 16` does
  not fit in `4` bits), `checkSumSqCode` terminates without faulting and sets `bOk = 0`.
* **Secondary insertion collision vs. success (`secTryInsert_collision_vs_success`):** on colliding
  bucket `[0, 1]` with `M = 2` (`4` slots), seed `0` collides (`bOk = 0`) while seed `2` succeeds
  (`bOk = 1`) and writes exact slots `[1, 2, 0, 0]`.
* **Compiled standard-basis randomized builder (`sampleKeys_buildCode_toStandard`):**
  `(buildCode.mapSimulates .exactStandard).program bBase` on `sampleKeys = [0, 1, 7, 15]` at
  `w₀ = 4`, `w = 8`, `inBase = 0`, `outBase = 10` halts almost surely without faulting in expected
  `≤ 5527` instructions, preserves sentinel memory `mem 200 = 42`, and outputs a valid FKS table of
  size `≤ 118` words.
* **End-to-end build-then-lookup (`sampleKeys_build_then_lookup`):** every supported output of
  `buildCode` on `sampleKeys` satisfies `Rep` and answers queries `0` (hit), `5` (colliding miss),
  `15` (boundary hit), and `16` (out-of-universe miss) via `lookupCode.mapSimulates .exactStandard`
  in `≤ 41` deterministic instructions.
* **Empty-set tight-word-width boundary (`emptyKeys_build_then_lookup_w4`):** `keys = []`,
  `w₀ = 2`, `w = 4` (`buildSpace 0 = 9 < 16`) builds without overflowing any constant and answers
  `0` and `15` with `0`.
-/

public section

namespace CslibFrontierTests.WordRAMPerfectHashingBuild

open Cslib.WordRAM Cslib.Probability
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Reg
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildReg

/-! ### Deterministic helper boundary tests -/

/-- At `w = 4` (`2 ^ 4 = 16`), `n = 3` (`4 * n = 12 < 16`), a bucket of size `4` has `4 ^ 2 = 16`
which overflows `4` bits, yet `checkSumSqCode` guards via `rem / b < b` and returns `bOk = 0`
without faulting. -/
theorem checkSumSq_overflow_guard_w4 :
    let d : Data rBuild :=
      { regs := fun r =>
          if r = bN then 3
          else if r = bWork then 0
          else if r = bM0 then 4
          else if r = bZero then 0
          else if r = bOne then 1
          else 0
        mem := fun a => if a = 0 then 4 else 0 }
    ∃ y, ExecWithin 4 checkSumSqCode d y 54 ∧ y.regs bOk = 0 ∧ y.mem = d.mem := by
  intro d
  let cnt (j : ℕ) : ℕ := if j = 0 then 4 else 0
  obtain ⟨y, hy, hym, _, hok, hbit⟩ := checkSumSqCode_execWithin (w := 4) (n := 3) (m₀ := 4)
    (workBase := 0) (d := d) (by decide) (by decide) (by decide) cnt
    (fun j _ => by simp [d, cnt]) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hgt : ¬(∑ j ∈ Finset.range 4, cnt j ^ 2 ≤ 4 * 3) := by decide
  have h0 : y.regs bOk = 0 := by
    rcases hbit with h0 | h1
    · exact h0
    · exact absurd (hok.mp h1) hgt
  exact ⟨y, hy, h0, hym⟩

/-- On colliding bucket `L = [0, 1]` (`w₀ = 4`, `M = 2`, `4` slots at `[20, 24)`):
* `seed = 0` (`a = 1`) collides `0` and `1` into slot `0`, so `secTryInsertCode` returns `bOk = 0`;
* `seed = 2` (`a = 5`) maps `0 ↦ 0`, `1 ↦ 1`, so `secTryInsertCode` returns `bOk = 1` and stores
  exact slots `[1, 2, 0, 0]`. -/
theorem secTryInsert_collision_vs_success :
    let mkState (sd : ℕ) : Data rBuild :=
      { regs := fun r =>
          if r = bBase then 10
          else if r = bRelOff then 10
          else if r = bStart then 0
          else if r = bTarget then 2
          else if r = bWidth then 4
          else if r = bZero then 0
          else if r = bOne then 1
          else if r = bTwo then 2
          else if r = bMask then 15
          else if r = bShift then 2
          else if r = bSeed then sd
          else 0
        mem := fun a => if a = 0 then 0 else if a = 1 then 1 else 99 }
    (∃ y₀, ExecWithin 8 secTryInsertCode (mkState 0) y₀ 61 ∧ y₀.regs bOk = 0) ∧
    (∃ y₂, ExecWithin 8 secTryInsertCode (mkState 2) y₂ 61 ∧ y₂.regs bOk = 1 ∧
      y₂.mem 20 = 1 ∧ y₂.mem 21 = 2 ∧ y₂.mem 22 = 0 ∧ y₂.mem 23 = 0 ∧ y₂.mem 30 = 99) := by
  intro mkState
  let L : List (Fin (2 ^ 4)) := [0, 1]
  have hslice (sd : ℕ) : ∀ k (hk : k < L.length), (mkState sd).mem (0 + k) = L[k].val := by
    intro k hk
    have hk' : k < 2 := hk
    interval_cases k <;> rfl
  constructor
  · obtain ⟨y₀, hy₀, _, hok, hbit, _, _⟩ := secTryInsertCode_execWithin (w := 8) (w₀ := 4) (M := 2)
      (outBase := 10) (relOff := 10) (sliceBase := 0) (by decide) (by decide) (by decide)
      ⟨0, by decide⟩ (L := L) (by decide) (by decide) (by decide) (by decide) (hslice 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hnot : ¬Set.InjOn (multiplyShift 4 2 ⟨0, by decide⟩) (L.toFinset : Set (Fin 16)) := by
      intro hinj
      have h0 : (0 : Fin 16) ∈ (L.toFinset : Set (Fin 16)) := by decide
      have h1 : (1 : Fin 16) ∈ (L.toFinset : Set (Fin 16)) := by decide
      have heq := hinj h0 h1 (by decide)
      exact absurd heq (by decide)
    have h0 : y₀.regs bOk = 0 := by
      rcases hbit with h0 | h1
      · exact h0
      · exact absurd (hok.mp h1) hnot
    exact ⟨y₀, hy₀, h0⟩
  · obtain ⟨y₂, hy₂, _, hok, _, hsl, hfr⟩ := secTryInsertCode_execWithin (w := 8) (w₀ := 4) (M := 2)
      (outBase := 10) (relOff := 10) (sliceBase := 0) (by decide) (by decide) (by decide)
      ⟨2, by decide⟩ (L := L) (by decide) (by decide) (by decide) (by decide) (hslice 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hinj : Set.InjOn (multiplyShift 4 2 ⟨2, by decide⟩) (L.toFinset : Set (Fin 16)) := by
      have h : ∀ x ∈ L.toFinset, ∀ y ∈ L.toFinset,
          multiplyShift 4 2 ⟨2, by decide⟩ x = multiplyShift 4 2 ⟨2, by decide⟩ y → x = y := by
        decide
      exact fun x hx y hy hxy => h x hx y hy hxy
    have h1 : y₂.regs bOk = 1 := hok.mpr hinj
    have hs := hsl h1
    refine ⟨y₂, hy₂, h1,
      (hs 0 (by decide)).2 0 (by decide) (by decide),
      (hs 1 (by decide)).2 1 (by decide) (by decide),
      (hs 2 (by decide)).1.mpr (by decide),
      (hs 3 (by decide)).1.mpr (by decide),
      (hfr 30 (by decide)).trans (by decide)⟩

/-! ### End-to-end randomized FKS build and lookup tests -/

/-- Four distinct `4`-bit keys (`0`, `1`, `7`, `15`). -/
def sampleKeys : List (Fin (2 ^ 4)) := [0, 1, 7, 15]

/-- Initial `8`-bit Word-RAM state holding `sampleKeys` at `[0, 4)`, output base `10`, and
sentinel `mem 200 = 42` outside `[10, 10 + buildSpace 4) = [10, 183)`. -/
def sampleInputData : Data rBuild where
  regs r :=
    if r = bIn then 0
    else if r = bN then 4
    else if r = bW0 then 4
    else if r = bBase then 10
    else 0
  mem a :=
    if a = 0 then 0
    else if a = 1 then 1
    else if a = 2 then 7
    else if a = 3 then 15
    else if a = 200 then 42
    else 0

private theorem sampleInputData_keys :
    ∀ i (hi : i < sampleKeys.length), sampleInputData.mem (0 + i) = sampleKeys[i].val := by
  intro i hi
  have hi' : i < 4 := hi
  interval_cases i <;> rfl

private theorem sampleInputData_bounded : sampleInputData.Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · fin_cases i <;> decide
  · dsimp only [sampleInputData]; split_ifs <;> decide

/-- Compiled standard-basis randomized builder on `sampleKeys` (`w₀ = 4`, `w = 8`): halts almost
surely without faulting in expected `≤ 5527` instructions, preserves sentinel `mem 200 = 42`, and
produces a valid FKS table of size `≤ 118` words on every supported outcome. -/
theorem sampleKeys_buildCode_toStandard :
    ∃ μ : PMF (Data rBuild),
      expectedTime 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ≤ (5527 : ℕ) ∧
      RandFaultFree 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ∧
      AlmostSurelyHalts 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ∧
      ∀ y ∈ μ.support,
        y.regs bBase = 10 ∧ y.mem 200 = 42 ∧
        ∃ T : Table 4, T.Valid sampleKeys ∧ T.wordSize sampleKeys ≤ 118 ∧
          T.StoredAt sampleKeys 10 y.mem := by
  obtain ⟨μ, hexp, hff, hash, _, hsupp⟩ := buildCode_toStandard_program_halts (w := 8) (w₀ := 4)
    (inBase := 0) (outBase := 10) (by decide) (by decide) (keys := sampleKeys) (by decide)
    (by decide) (by decide) (by decide) sampleInputData_keys
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hexp, hff, hash, fun y hy => ?_⟩
  obtain ⟨hb, ⟨T, hvalid, _, hws, hst⟩, hfr⟩ := hsupp y hy
  exact ⟨hb, (hfr 200 (by decide)).trans (by decide), T, hvalid, hws, hst⟩

/-- End-to-end build-then-lookup on `sampleKeys` (`w₀ = 4`, `w = 8`): every supported output of
`buildCode` satisfies `Rep` and answers `0` (`1`), `5` (`0`), `15` (`1`), and `16` (`0`) in `≤ 41`
standard-basis deterministic instructions. -/
theorem sampleKeys_build_then_lookup :
    ∃ μ,
      ExecCodeDist 8 (buildCode.mapSimulates .exactStandard) sampleInputData μ 5526 ∧
      ∀ y ∈ μ.support,
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 0), y.mem⟩ z 41 ∧ z.regs regOut = 1) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 5), y.mem⟩ z 41 ∧ z.regs regOut = 0) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 15), y.mem⟩ z 41 ∧ z.regs regOut = 1) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 16), y.mem⟩ z 41 ∧ z.regs regOut = 0) := by
  obtain ⟨μ, _, hstd, hlu⟩ := build_then_lookup (w := 8) (w₀ := 4) (inBase := 0) (outBase := 10)
    (by decide) (by decide) (keys := sampleKeys) (by decide) (by decide) (by decide) (by decide)
    sampleInputData_bounded sampleInputData_keys (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hstd, fun y hy => ?_⟩
  obtain ⟨_, _, z0, hz0, _, h0⟩ := hlu y hy 0 (by decide)
  obtain ⟨_, _, z5, hz5, _, h5⟩ := hlu y hy 5 (by decide)
  obtain ⟨_, _, z15, hz15, _, h15⟩ := hlu y hy 15 (by decide)
  obtain ⟨_, _, z16, hz16, _, h16⟩ := hlu y hy 16 (by decide)
  exact ⟨⟨z0, hz0, by simpa [show (0 : ℕ) ∈ keySet sampleKeys by decide] using h0⟩,
    ⟨z5, hz5, by simpa [show (5 : ℕ) ∉ keySet sampleKeys by decide] using h5⟩,
    ⟨z15, hz15, by simpa [show (15 : ℕ) ∈ keySet sampleKeys by decide] using h15⟩,
    ⟨z16, hz16, by simpa [show (16 : ℕ) ∉ keySet sampleKeys by decide] using h16⟩⟩

/-- Tight-word-width empty-set boundary (`keys = []`, `w₀ = 2`, `w = 4`, `buildSpace 0 = 9 < 16`):
verifies `buildCode` never overflows constants even at `w = 4` and answers `0` and `15` with `0`. -/
theorem emptyKeys_build_then_lookup_w4 :
    let x₀ : Data rBuild :=
      { regs := fun r =>
          if r = bIn then 9
          else if r = bN then 0
          else if r = bW0 then 2
          else if r = bBase then 0
          else 0
        mem := fun _ => 0 }
    ∃ μ,
      ExecCodeDist 4 buildCode x₀ μ 214 ∧
      ∀ y ∈ μ.support,
        (∃ z, ExecWithin 4 lookupCode ⟨encode 0 (.member 0), y.mem⟩ z 41 ∧ z.regs regOut = 0) ∧
        (∃ z, ExecWithin 4 lookupCode ⟨encode 0 (.member 15), y.mem⟩ z 41 ∧ z.regs regOut = 0) := by
  intro x₀
  have hbdd : x₀.Bounded 4 := by
    refine ⟨fun i => ?_, fun _ => fits_zero 4⟩
    fin_cases i <;> decide
  obtain ⟨μ, hex, _, hlu⟩ := build_then_lookup (w := 4) (w₀ := 2) (inBase := 9) (outBase := 0)
    (by decide) (by decide) (keys := ([] : List (Fin (2 ^ 2)))) (by decide) (by decide)
    (by decide) (by decide) hbdd (fun _ hi => by simp at hi)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hex, fun y hy => ?_⟩
  obtain ⟨_, ⟨z0, hz0, _, h0⟩, _⟩ := hlu y hy 0 (by decide)
  obtain ⟨_, ⟨z15, hz15, _, h15⟩, _⟩ := hlu y hy 15 (by decide)
  exact ⟨⟨z0, hz0, by simpa [keySet] using h0⟩, ⟨z15, hz15, by simpa [keySet] using h15⟩⟩

end CslibFrontierTests.WordRAMPerfectHashingBuild
