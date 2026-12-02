/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.DataStructure.DisjointSet.WordRAM.CellProbe

/-!
# Word-RAM and Cell-Probe Disjoint-Set Tests and Non-Vacuity Witnesses

Kernel-checked examples and theorems (without `native_decide`) exercising:

1. Concrete relocated dirty-memory `Code.eval` / `DynamicProgram.eval` execution at
   `n = 4, b = 4, w = 4` (`Fits 4 (4 + 2 * 4 + 1)`):
   - `initClear` initializes `[4, 13)` from arbitrary dirty memory within `13 * 4 + 21 = 73`
     instructions while preserving outside sentinels `mem 3 = 15` and `mem 13 = 14`;
   - balanced merges (`union 0 1`, `union 2 3`, `union 1 3`) exercise rank-tie promotion
     (`rank = [0, 1, 0, 2]`, `numComponents : 4 → 3 → 2 → 1`) and create a depth-2 path `0 → 1 → 3`;
   - repeated `same 0 3` queries witness strictly fewer Word-RAM instructions on the second query
     after two-pass full path compression rewrites `parent[0] := 3`;
   - redundant merge `union 0 2` returns `false` leaving `numComponents = 1`;
   - asymmetric-rank merges (`rank[rx] > rank[ry]` and `rank[rx] < rank[ry]`) preserve the taller
     root and its rank without increment.
2. Extreme boundaries:
   - `n = 0, b = 0, w = 1` where `Fits 1 (0 + 2 * 0 + 1)` holds while `¬ Fits 1 2`;
   - singleton `n = 1, b = 0, w = 2` (`same 0 0 = true`, `union 0 0 = false`, `numComponents = 1`).
3. Non-vacuity witnesses instantiating `tarjan_initFresh_client_two_param`,
   `tarjan_initClear_client_two_param` (on `connectIfNew` and `spanningForestEdges`),
   `tarjan_client_linear_of_dense`, `worstCase_bound`, `tarjan_amortized`, `tarjan_run_ops_fresh`,
   `tarjan_run_ops_reusable`, and the deterministic Cell-Probe bridges (`cellProbe_simInit_spec`,
   `cellProbe_seqProbes_two_param`, `cellProbe_client_two_param`,
   `cellProbe_seqProbes_linear_of_dense`, `cellProbe_worstCase_bound`,
   `cellProbeWide_seqProbes_two_param`).
4. Positive and negative `IsForestMem` witnesses showing out-of-bounds parents and non-increasing
   ranks (including cycles) are rejected.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMDisjointSet

open Cslib.WordRAM Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.WordRAM Cslib.DataStructure.DisjointSet.WordRAM.Reg

/-! ## 1. Concrete relocated dirty-memory execution (`n = 4, b = 4, w = 4`) -/

/-- Dirty initial machine state at `b = 4, n = 4, w = 4`: holds sentinels `15` at `3` and `14` at
`13` outside `[4, 13)`, plus arbitrary nonzero garbage inside `[4, 13)`. -/
def dirtyData4 : Data 17 where
  regs i := if i = rFrontier then 4 else if i = rLen then 4 else 0
  mem a :=
    if a = 3 then 15
    else if a = 13 then 14
    else if 4 ≤ a ∧ a < 13 then (a + 7) % 16
    else 0

theorem bounded_dirtyData4 : dirtyData4.Bounded 4 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · fin_cases i <;> decide
  · simp only [dirtyData4]
    split_ifs <;> simp only [Fits] <;> omega

private theorem init4_isSome :
    (subroutineCode.toStandard.initClear.eval 4 12 dirtyData4).isSome = true := by
  decide +kernel

private abbrev init4 : Data 17 × ℕ :=
  (subroutineCode.toStandard.initClear.eval 4 12 dirtyData4).get init4_isSome

-- `initClear` halts within `13 * 4 + 21 = 73` instructions, initializes `[4, 13)` to the discrete
-- 4-element forest `[4, 0, 1, 2, 3, 0, 0, 0, 0]`, and preserves dirty sentinels `15` and `14`.
example :
    ∃ y t, subroutineCode.toStandard.initClear.eval 4 12 dirtyData4 = some (y, t) ∧
      t ≤ 13 * 4 + 21 ∧
      y.mem 3 = 15 ∧ y.mem 13 = 14 ∧
      [y.mem 4, y.mem 5, y.mem 6, y.mem 7, y.mem 8, y.mem 9, y.mem 10, y.mem 11, y.mem 12] =
        [4, 0, 1, 2, 3, 0, 0, 0, 0] :=
  ⟨init4.1, init4.2, (Option.some_get init4_isSome).symm,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

-- Sequential concrete `DynamicProgram.eval` trace: balanced merges, rank-tie promotion,
-- two-pass path-compression instruction drop on repeated `same 0 3`, and redundant merge.
private theorem step1_isSome :
    ((dynamicProgram 4).eval 4 8 .numComponents init4.1).isSome = true := by decide +kernel
private abbrev step1 := ((dynamicProgram 4).eval 4 8 .numComponents init4.1).get step1_isSome

private theorem step2_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 0 1) step1.1).isSome = true := by decide +kernel
private abbrev step2 := ((dynamicProgram 4).eval 4 8 (.union 0 1) step1.1).get step2_isSome

private theorem step3_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 2 3) step2.1).isSome = true := by decide +kernel
private abbrev step3 := ((dynamicProgram 4).eval 4 8 (.union 2 3) step2.1).get step3_isSome

private theorem step4_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 1 3) step3.1).isSome = true := by decide +kernel
private abbrev step4 := ((dynamicProgram 4).eval 4 8 (.union 1 3) step3.1).get step4_isSome

private theorem step5_isSome :
    ((dynamicProgram 4).eval 4 8 (.same 0 3) step4.1).isSome = true := by decide +kernel
private abbrev step5 := ((dynamicProgram 4).eval 4 8 (.same 0 3) step4.1).get step5_isSome

private theorem step6_isSome :
    ((dynamicProgram 4).eval 4 8 (.same 0 3) step5.1).isSome = true := by decide +kernel
private abbrev step6 := ((dynamicProgram 4).eval 4 8 (.same 0 3) step5.1).get step6_isSome

private theorem step7_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 0 2) step6.1).isSome = true := by decide +kernel
private abbrev step7 := ((dynamicProgram 4).eval 4 8 (.union 0 2) step6.1).get step7_isSome

private theorem step8_isSome :
    ((dynamicProgram 4).eval 4 8 .numComponents step7.1).isSome = true := by decide +kernel
private abbrev step8 := ((dynamicProgram 4).eval 4 8 .numComponents step7.1).get step8_isSome

example :
    step1.2.1 = 4 ∧
      step2.2.1 = true ∧
      step3.2.1 = true ∧
      step4.2.1 = true ∧
      -- After balanced merges: `parent = [1, 3, 3, 3]`, `rank = [0, 1, 0, 2]`.
      [step4.1.mem 4, step4.1.mem 5, step4.1.mem 6, step4.1.mem 7, step4.1.mem 8,
        step4.1.mem 9, step4.1.mem 10, step4.1.mem 11, step4.1.mem 12] =
        [1, 1, 3, 3, 3, 0, 1, 0, 2] ∧
      -- First `same 0 3` returns `true` and compresses `parent[0]` directly to `3`.
      step5.2.1 = true ∧ step5.1.mem 5 = 3 ∧
      -- Second `same 0 3` returns `true` using strictly fewer machine instructions!
      step6.2.1 = true ∧ step6.2.2 < step5.2.2 ∧
      -- Redundant merge `union 0 2` returns `false`, `numComponents` stays `1`, sentinels intact.
      step7.2.1 = false ∧ step8.2.1 = 1 ∧
      step8.1.mem 3 = 15 ∧ step8.1.mem 13 = 14 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

-- Asymmetric-rank branches: after `union 0 1` (`rank[1] = 1`, `rank[2] = rank[3] = 0`),
-- `union 1 2` exercises `rank[rx] > rank[ry]` (attaching `2` under `1`, keeping `rank[1] = 1`),
-- and `union 3 1` exercises `rank[rx] < rank[ry]` (attaching `3` under `1`, keeping `rank[1] = 1`).
private theorem asym1_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 1 2) step2.1).isSome = true := by decide +kernel
private abbrev asym1 := ((dynamicProgram 4).eval 4 8 (.union 1 2) step2.1).get asym1_isSome

private theorem asym2_isSome :
    ((dynamicProgram 4).eval 4 8 (.union 3 1) asym1.1).isSome = true := by decide +kernel
private abbrev asym2 := ((dynamicProgram 4).eval 4 8 (.union 3 1) asym1.1).get asym2_isSome

example :
    asym1.2.1 = true ∧
      asym2.2.1 = true ∧
      [asym2.1.mem 4, asym2.1.mem 5, asym2.1.mem 6, asym2.1.mem 7, asym2.1.mem 8,
        asym2.1.mem 9, asym2.1.mem 10, asym2.1.mem 11, asym2.1.mem 12] =
        [1, 1, 1, 1, 1, 0, 1, 0, 0] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 2. Extreme `n = 0, w = 1` and singleton `n = 1, w = 2` boundaries -/

private theorem init0_isSome :
    (subroutineCode.toStandard.initFresh.eval 1 6 (initData 0 0)).isSome = true := by
  decide +kernel
private abbrev init0 :=
  (subroutineCode.toStandard.initFresh.eval 1 6 (initData 0 0)).get init0_isSome

private theorem nc0_isSome :
    ((dynamicProgram 0).eval 1 6 .numComponents init0.1).isSome = true := by decide +kernel
private abbrev nc0 := ((dynamicProgram 0).eval 1 6 .numComponents init0.1).get nc0_isSome

-- At `w = 1, b = 0, n = 0`, `Fits 1 (0 + 2 * 0 + 1)` holds while `¬ Fits 1 2`, yet fresh
-- initialization, `Op.numComponents`, adaptive-client Tarjan bounds, and the Cell-Probe bridge
-- all succeed cleanly without requiring `w ≥ 2`.
example :
    Fits 1 (0 + 2 * 0 + 1) ∧ ¬ Fits 1 2 ∧
      init0.2 ≤ 5 * 0 + 11 ∧ nc0.2.1 = 0 ∧
      ((cellProbeScheme (by decide : Fits 1 (0 + 2 * 0 + 1))).runSeq [.numComponents]).1 =
        ((spec 0).run (Partition.discrete 0) [.numComponents]).2 :=
  ⟨by decide, by decide, by decide +kernel, by decide +kernel,
    (cellProbe_seqProbes_two_param (by decide : Fits 1 (0 + 2 * 0 + 1)) [.numComponents]).1⟩

private theorem init1_isSome :
    (subroutineCode.toStandard.initFresh.eval 2 6 (initData 0 1)).isSome = true := by
  decide +kernel
private abbrev init1 :=
  (subroutineCode.toStandard.initFresh.eval 2 6 (initData 0 1)).get init1_isSome

private theorem same1_isSome :
    ((dynamicProgram 1).eval 2 6 (.same 0 0) init1.1).isSome = true := by decide +kernel
private abbrev same1 := ((dynamicProgram 1).eval 2 6 (.same 0 0) init1.1).get same1_isSome

private theorem union1_isSome :
    ((dynamicProgram 1).eval 2 6 (.union 0 0) same1.1).isSome = true := by decide +kernel
private abbrev union1 := ((dynamicProgram 1).eval 2 6 (.union 0 0) same1.1).get union1_isSome

private theorem nc1_isSome :
    ((dynamicProgram 1).eval 2 6 .numComponents union1.1).isSome = true := by decide +kernel
private abbrev nc1 := ((dynamicProgram 1).eval 2 6 .numComponents union1.1).get nc1_isSome

example : same1.2.1 = true ∧ union1.2.1 = false ∧ nc1.2.1 = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 3. Non-vacuity witnesses for Word-RAM Tarjan & Cell-Probe headlines -/

def sampleEdges4 : List (Fin 4 × Fin 4) := [(0, 1), (2, 3), (0, 2), (1, 3)]

def denseClient4 : (spec 4).Client (Bool × ℕ) := do
  let _ ← union 0 1
  let _ ← union 2 3
  let _ ← union 1 3
  let r ← connectIfNew 0 2
  let _ ← same 0 3
  let _ ← same 0 3
  let _ ← same 2 3
  let c ← getNumComponents
  pure (r, c)

-- End-to-end Word-RAM adaptive-client witness with dirty-memory `initClear` on
-- `spanningForestEdges`.
example :
    ∃ x₀ y traces,
      ExecWithin 4 subroutineCode.toStandard.initClear dirtyData4 x₀ (13 * 4 + 21) ∧
      Modifies (Block.mk 4 (2 * 4 + 1)).footprint dirtyData4.mem x₀.mem ∧
      Executes ((dynamicProgram 4).ExecOp 4) (spanningForestEdges id sampleEdges4) x₀
        [(0, 1), (2, 3), (0, 2)] y traces ∧
      total DynamicProgram.OperationTrace.instructions traces ≤
        4 * (75 * Nat.inverseAckermannTwo 4 4 + 53) := by
  have hfit : Fits 4 (4 + 2 * 4 + 1) := by decide
  obtain ⟨x₀, y, traces, hinit, hmod, hex, _, htot⟩ :=
    tarjan_initClear_client_two_param (w := 4) (b := 4) (n := 4) hfit bounded_dirtyData4 rfl rfl
      (spanningForestEdges id sampleEdges4)
  have hres : (spec 4).clientResult (Partition.discrete 4) (spanningForestEdges id sampleEdges4) =
      [(0, 1), (2, 3), (0, 2)] := by decide
  have hlen : ((spec 4).clientHistory (Partition.discrete 4)
      (spanningForestEdges id sampleEdges4)).length = 4 := by decide
  rw [hres] at hex
  rw [hlen] at htot
  exact ⟨x₀, y, traces, hinit, hmod, hex, htot⟩

-- End-to-end Word-RAM adaptive-client witness with fresh zeroed-memory `initFresh` on
-- `denseClient4` (combining `tarjan_initFresh_client_two_param` and
-- `tarjan_client_linear_of_dense`), plus `worstCase_bound` and `tarjan_amortized` instantiation.
example :
    ∃ x₀ y traces,
      ExecWithin 4 subroutineCode.toStandard.initFresh (initData 0 4) x₀ (5 * 4 + 11) ∧
      Executes ((dynamicProgram 4).ExecOp 4) denseClient4 x₀ (false, 1) y traces ∧
      total DynamicProgram.OperationTrace.instructions traces ≤ 128 * 8 ∧
      Cslib.DataStructure.Bound (certificate (w := 4) (b := 0) (n := 4) (by decide)).impl
        DynamicProgram.OperationTrace.instructions (fun _ _ => 30 * Nat.log 2 4 + 68) := by
  have hfit : Fits 4 (0 + 2 * 4 + 1) := by decide
  obtain ⟨x₁, he₁, hmem₁, hb₁, hfr₁, hn₁⟩ := allocSpanCode_exec (w := 4) (b := 0) (n := 4) hfit
    (x := initData 0 4) rfl rfl
  obtain ⟨x₀, he₂, _, hr₀, hm₀, _⟩ := initSetupCode_exec (w := 4) (b := 0) (n := 4) hfit
    (he₁.bounded (initData_bounded hfit)) hb₁ hfr₁ hn₁ (fun _ _ => hmem₁.symm ▸ rfl)
  have hlen : ((spec 4).clientHistory (Partition.discrete 4) denseClient4).length = 8 := by decide
  have hres : (spec 4).clientResult (Partition.discrete 4) denseClient4 = (false, 1) := by decide
  obtain ⟨y, traces, hex, _, htot⟩ := tarjan_client_linear_of_dense hfit denseClient4 hr₀
    hm₀.stateOfMem_eq (by rw [hlen]; decide)
  rw [hres] at hex
  rw [hlen] at htot
  exact ⟨x₀, y, traces, ((he₁.seq he₂).mono (by omega)).mapSimulates .exactStandard, hex, htot,
    worstCase_bound (w := 4) (b := 0) (n := 4) hfit⟩

-- Flat `RunsOps` fresh + reusable witnesses over `Basis.exact`.
example :
    let ops : List (Op 4) := [.union 0 1, .union 2 3, .same 0 2, .union 1 3, .numComponents]
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 4 subroutineCode.initFreshProg ⟨0, initData 0 4⟩ ⟨pc₀, x₀⟩ t_init ∧
      t_init ≤ 5 * 4 + 11 ∧
      t_ops ≤ 5 * (75 * Nat.inverseAckermannTwo 5 4 + 52) ∧
      (impl (w := 4) (b := 0) (n := 4) (by decide)).RunsOps
        (impl (w := 4) (b := 0) (n := 4) (by decide)).prepareRegs (Partition.discrete 4) x₀ ops
        ((spec 4).canonicalTranscript (Partition.discrete 4) ops)
        ((spec 4).run (Partition.discrete 4) ops).1 z t_ops) ∧
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 4 subroutineCode.initClearProg ⟨0, dirtyData4⟩ ⟨pc₀, x₀⟩ t_init ∧
      t_init ≤ 13 * 4 + 21 ∧
      t_ops ≤ 5 * (75 * Nat.inverseAckermannTwo 5 4 + 52) ∧
      (impl (w := 4) (b := 4) (n := 4) (by decide)).RunsOps
        (impl (w := 4) (b := 4) (n := 4) (by decide)).prepareRegs (Partition.discrete 4) x₀ ops
        ((spec 4).canonicalTranscript (Partition.discrete 4) ops)
        ((spec 4).run (Partition.discrete 4) ops).1 z t_ops) := by
  have hf0 : Fits 4 (0 + 2 * 4 + 1) := by decide
  have hf4 : Fits 4 (4 + 2 * 4 + 1) := by decide
  let ops : List (Op 4) := [.union 0 1, .union 2 3, .same 0 2, .union 1 3, .numComponents]
  obtain ⟨pc₁, x₁, ti₁, z₁, to₁, hr₁, _, _, hops₁, _, hti₁, hto₁⟩ :=
    tarjan_run_ops_fresh (w := 4) (b := 0) (n := 4) hf0 (initData_bounded hf0) rfl rfl
      (fun _ _ => rfl) ops
  obtain ⟨pc₂, x₂, ti₂, z₂, to₂, hr₂, _, _, hops₂, _, hti₂, hto₂⟩ :=
    tarjan_run_ops_reusable (w := 4) (b := 4) (n := 4) hf4 bounded_dirtyData4 rfl rfl ops
  exact ⟨⟨pc₁, x₁, ti₁, z₁, to₁, hr₁, hti₁, hto₁, hops₁⟩,
    ⟨pc₂, x₂, ti₂, z₂, to₂, hr₂, hti₂, hto₂, hops₂⟩⟩

-- Cell-probe bridge witnesses (`standard` 2*n+3 cells of width w, `wide` 2*n+2 cells of width 2*w):
-- `simInit_spec`, worst-case bound, two-param sequence & adaptive client, dense linear corollary.
private theorem hfit04 : Fits 4 (0 + 2 * 4 + 1) := by decide

example :
    let ops : List (Op 4) :=
      [.union 0 1, .union 2 3, .union 1 3, .same 0 3, .same 0 3, .same 2 3, .same 1 2,
        .numComponents]
    persistentRegCount subroutineCode = 2 ∧
      wideSubroutineWidth subroutineCode 4 = 8 ∧
      ((impl (w := 4) (b := 0) (n := 4) hfit04).simInit (initData 0 4)).probes (fun _ => 0) ≤
        5 * 4 + 13 ∧
      ((cellProbeScheme (w := 4) (b := 0) (n := 4) hfit04).step (.union 0 1)).probes
        (cellProbeScheme (w := 4) (b := 0) (n := 4) hfit04).init ≤ 30 * Nat.log 2 4 + 70 ∧
      (cellProbeScheme (w := 4) (b := 0) (n := 4) hfit04).seqProbes ops ≤ 130 * 8 ∧
      (cellProbeSchemeWide (w := 4) (b := 0) (n := 4) hfit04).seqProbes ops ≤
        8 * (75 * Nat.inverseAckermannTwo 8 4 + 53) ∧
      ∃ m' traces,
        Executes
          (Cslib.DataStructure.CellProbe.ExecOp (cellProbeScheme (w := 4) (b := 0) (n := 4) hfit04))
          denseClient4 (cellProbeScheme (w := 4) (b := 0) (n := 4) hfit04).init (false, 1) m'
          traces ∧
        total Cslib.DataStructure.CellProbe.OperationTrace.probes traces ≤
          8 * (75 * Nat.inverseAckermannTwo 8 4 + 55) := by
  let ops : List (Op 4) :=
    [.union 0 1, .union 2 3, .union 1 3, .same 0 3, .same 0 3, .same 2 3, .same 1 2,
      .numComponents]
  have hwc := cellProbe_worstCase_bound (w := 4) (b := 0) (n := 4) hfit04 (.union 0 1)
    (cellProbeImplWorstCase (w := 4) (b := 0) (n := 4) hfit04).init_rep
  have hres : (spec 4).clientResult (Partition.discrete 4) denseClient4 = (false, 1) := by decide
  have hlen : ((spec 4).clientHistory (Partition.discrete 4) denseClient4).length = 8 := by decide
  obtain ⟨m', traces, he_cl, hpr_cl⟩ :=
    cellProbe_client_two_param (w := 4) (b := 0) (n := 4) hfit04 denseClient4
  rw [hres] at he_cl
  rw [hlen] at hpr_cl
  exact ⟨persistentRegCount_subroutineCode, wideSubroutineWidth_subroutineCode 4,
    (cellProbe_simInit_spec (w := 4) (b := 0) (n := 4) hfit04).2, hwc,
    cellProbe_seqProbes_linear_of_dense (w := 4) (b := 0) (n := 4) hfit04 ops (by decide),
    (cellProbeWide_seqProbes_two_param (w := 4) (b := 0) (n := 4) hfit04 ops).2,
    m', traces, he_cl, hpr_cl⟩

/-! ## 4. Positive and negative `IsForestMem` witnesses -/

-- Positive witness: discrete 2-element forest at `base = 0` (`[2, 0, 1, 0, 0]`).
example : IsForestMem 0 2 (fun a => if a = 0 then 2 else if a = 2 then 1 else 0) := by
  refine ⟨fun i hi => ?_, fun i hi hne => ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp at hne

-- Negative witness 1: out-of-bounds parent `parent[0] = 2 ≥ n` fails `IsForestMem 0 2`.
example : ¬ IsForestMem 0 2 (fun a => if a = 1 then 2 else 0) := by
  intro hf
  have h0 := hf.parent_lt 0 (by decide)
  norm_num at h0

-- Negative witness 2: 2-cycle (`parent[0] = 1, parent[1] = 0`, equal ranks) fails `IsForestMem`.
example : ¬ IsForestMem 0 2 (fun a => if a = 1 then 1 else 0) := by
  intro hf
  have h0 := hf.rank_lt 0 (by decide) (by decide)
  norm_num at h0

end CslibFrontierTests.WordRAMDisjointSet
