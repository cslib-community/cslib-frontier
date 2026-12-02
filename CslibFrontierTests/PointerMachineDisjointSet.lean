/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.DataStructure.DisjointSet.PointerMachine.WordRAM
import Mathlib.Tactic.FinCases

/-!
# Concrete Tests and Non-Vacuity Witnesses for Pointer-Machine & Word-RAM Union–Find

These kernel-checked tests (using no `native_decide`) exercise:

1. Concrete execution of `makeSetCode.program` and `disjointSetCode.program` with `extra = 1`
   client payload field, `regs = 1` client scalar register, and a pre-existing external sentinel
   heap record at address `0`:
   * dynamic allocation of `5` singleton nodes in exact `5` instructions each;
   * all four branches of union-by-rank (`rx = ry`, `rank[ry] < rank[rx]`, `rank[rx] < rank[ry]`,
     and rank-tie increment `rank[rx] = rank[ry]`);
   * **strictly fewer pointer-machine instructions** on a repeated `same` query after two-pass
     path compression flattens a depth-2 path;
   * exact preservation of heap size (zero allocation during `same`/`union`), all extra payloads,
     the client scalar register, and the pre-existing external sentinel record;
   * `n = 1` self-`same` (`true`) and self-`union` (`false`) boundaries.
2. Positive and negative `RepresentsForest` witnesses (valid singleton, rejected duplicate address,
   rejected rank mismatch).
3. Non-vacuity witnesses instantiating:
   * `makeSet_then_disjointSetSeq_tarjan_two_param` (pointer-machine two-parameter bound);
   * `disjointSetSeq_linear_of_dense` (pointer-machine linear dense corollary);
   * `disjointSet_worstCase_bound` (per-operation logarithmic bound);
   * `makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param` (compiled standard word-RAM end-to-end
     theorem with an explicit `8`-bit word-fit witness and external sentinel record).
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

open Cslib.PointerMachine Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.PointerMachine
open Cslib.PointerMachine.WordRAM (Repr Fits encodeState repr_encodeState nodeAddr regCount)
open Cslib.PointerMachine.WordRAM.Natural (model scalars)

/-- Layout with `extra = 1` payload field and `regs = 1` client scalar register. -/
private abbrev L := layout 1 1

private abbrev mkProg : List (Instr model L) :=
  (makeSetCode (extra := 1) (regs := 1)).program

private abbrev dsProg : List (Instr model L) :=
  (disjointSetCode (extra := 1) (regs := 1)).program

/-- Tail-recursive bounded step counter returning `(finalState, stepsBeforeHalt)`. -/
private def runCountAux (code : List (Instr model L)) :
    ℕ → State model L → ℕ → State model L × ℕ
  | 0, s, n => (s, n)
  | fuel + 1, s, n =>
    match step code s with
    | none => (s, n)
    | some t => runCountAux code fuel t (n + 1)

private def runMakeSet (s : State model L) : State model L × ℕ :=
  runCountAux mkProg 20 { s with pc := 0 } 0

private def runOp {n : ℕ} (addr : Fin n → ℕ) (s : State model L) (op : PMOp n) :
    State model L × ℕ :=
  let sIn : State model L :=
    { ((s.setPtr PtrReg.argX (some (addr op.argX))).setPtr PtrReg.argY
        (some (addr op.argY))).setData DataReg.tagAns op.tag with pc := 0 }
  runCountAux dsProg 200 sIn 0

/-- Decidable snapshot of a heap node's parent pointer, rank, and extra payload. -/
private structure NodeView where
  parent : Option ℕ
  rank : ℕ
  payload : ℕ
  deriving DecidableEq

private def nodeView (s : State model L) (a : ℕ) : Option NodeView :=
  (s.heap[a]?).map fun r => ⟨r.ptr Field.parent, r.data Field.rank, r.data (Field.extraField 0)⟩

/-- External sentinel record at address `0` (payload `55`, rank `77`, self-parent `some 0`). -/
private def sentinelRec : Record model L where
  ptr _ := some 0
  data f := if f.val = 0 then 77 else 55

/-- Initial pointer-machine state with 1 external sentinel record and client register `99`. -/
private def initState : State model L where
  pc := 0
  ptr _ := none
  data r := if r.val = 3 then 99 else 0
  heap := [sentinelRec]

/-! ### 1. Dynamic `makeSet` Allocation + External Heap Preservation -/

private def mk1 := runMakeSet initState
private def mk2 := runMakeSet mk1.1
private def mk3 := runMakeSet mk2.1
private def mk4 := runMakeSet mk3.1
private def mk5 := runMakeSet mk4.1

-- Each `makeSet` halts in exact 5 instructions (`4 + halt`), preserves sentinel & client reg.
example :
    mk1.2 + 1 = 5 ∧ mk2.2 + 1 = 5 ∧ mk3.2 + 1 = 5 ∧ mk4.2 + 1 = 5 ∧ mk5.2 + 1 = 5 ∧
    mk5.1.pc + 1 = mkProg.length ∧ mk5.1.heap.length = 6 ∧
    mk5.1.data (DataReg.clientData 0) = 99 ∧
    nodeView mk5.1 0 = some ⟨some 0, 77, 55⟩ ∧
    nodeView mk5.1 1 = some ⟨some 1, 0, 0⟩ ∧
    nodeView mk5.1 5 = some ⟨some 5, 0, 0⟩ := by
  decide +kernel

/-! ### 2. Union-by-Rank (All 4 Branches) & Path-Compression Speedup -/

/-- Attach distinct payloads `101..105` to the 5 newly allocated nodes (`addrs 1..5`). -/
private def withPayloads (s : State model L) : State model L :=
  { s with
    heap := s.heap.mapIdx fun a r =>
      if a = 0 then r
      else { r with data := Function.update r.data (Field.extraField 0) (100 + a) } }

private abbrev addr5 : Fin 5 → ℕ := fun i => 1 + i.val

private def s0 := withPayloads mk5.1
-- Rank-tie merges: `0` under `1` (rank[1] = 1), `2` under `3` (rank[3] = 1).
private def rU01 := runOp addr5 s0 (.union 0 1)
private def rU23 := runOp addr5 rU01.1 (.union 2 3)
-- Asymmetric merge (`rank[3] = 1 > rank[4] = 0`): `4` attaches under `3`, rank[3] stays `1`.
private def rU34 := runOp addr5 rU23.1 (.union 3 4)
-- Rank-tie merge (`rank[1] = 1 = rank[3]`): `1` attaches under `3`, rank[3] becomes `2`,
-- producing depth-2 path `0 → 1 → 3`.
private def rU13 := runOp addr5 rU34.1 (.union 1 3)
-- Redundant merge (`rx = ry = 3`): returns `0` (`false`).
private def rURed := runOp addr5 rU13.1 (.union 4 1)
-- First `same 0 4`: traverses `0 → 1 → 3` (2 hops) and compresses `0` directly to `3` (addr 4).
private def rSame1 := runOp addr5 rURed.1 (.same 0 4)
-- Second `same 0 4`: `0` now points directly to `3` (1 hop) — strictly fewer instructions!
private def rSame2 := runOp addr5 rSame1.1 (.same 0 4)

-- All union answers, ranks, path compression, strict instruction speedup, and framing checks.
example :
    rU01.1.data DataReg.tagAns = 1 ∧ rU23.1.data DataReg.tagAns = 1 ∧
    rU34.1.data DataReg.tagAns = 1 ∧ rU13.1.data DataReg.tagAns = 1 ∧
    rURed.1.data DataReg.tagAns = 0 ∧
    rSame1.1.data DataReg.tagAns = 1 ∧ rSame2.1.data DataReg.tagAns = 1 ∧
    -- Before `rSame1`, node `0` (addr 1) points to `1` (addr 2); after, directly to `3` (addr 4)!
    nodeView rURed.1 1 = some ⟨some 2, 0, 101⟩ ∧
    nodeView rSame1.1 1 = some ⟨some 4, 0, 101⟩ ∧
    -- Strict concrete instruction drop from path compression (`rSame2 < rSame1`)!
    rSame2.2 < rSame1.2 ∧
    -- Ranks: `rank[3] = 2`, `rank[1] = 1`, others `0`; all extra payloads preserved.
    nodeView rSame2.1 4 = some ⟨some 4, 2, 104⟩ ∧
    nodeView rSame2.1 2 = some ⟨some 4, 1, 102⟩ ∧
    nodeView rSame2.1 3 = some ⟨some 4, 0, 103⟩ ∧
    nodeView rSame2.1 5 = some ⟨some 4, 0, 105⟩ ∧
    -- Zero allocation, external sentinel record untouched, client scalar register untouched.
    rSame2.1.heap.length = 6 ∧
    nodeView rSame2.1 0 = some ⟨some 0, 77, 55⟩ ∧
    rSame2.1.data (DataReg.clientData 0) = 99 := by
  decide +kernel

-- Also test the `rank[rx] < rank[ry]` asymmetric branch (`union 4 3`, rank `0 < 1`).
private def rU43 := runOp addr5 rU23.1 (.union 4 3)

example :
    rU43.1.data DataReg.tagAns = 1 ∧
    nodeView rU43.1 5 = some ⟨some 4, 0, 105⟩ ∧
    nodeView rU43.1 4 = some ⟨some 4, 1, 104⟩ := by
  decide +kernel

/-! ### 3. `n = 1` Boundary Cases -/

private abbrev addr1 : Fin 1 → ℕ := fun _ => 1
private def r1Same := runOp addr1 mk1.1 (.same 0 0)
private def r1Union := runOp addr1 mk1.1 (.union 0 0)

example :
    r1Same.1.data DataReg.tagAns = 1 ∧ r1Same.2 + 1 = 19 ∧
    r1Union.1.data DataReg.tagAns = 0 ∧ r1Union.2 + 1 = 17 ∧
    r1Union.1.heap.length = 2 ∧
    nodeView r1Union.1 0 = some ⟨some 0, 77, 55⟩ := by
  decide +kernel

/-! ### 4. Positive and Negative `RepresentsForest` Witnesses -/

-- Positive witness: `mk1` represents `(UnionFind.init 1).uf` at address `1`.
example : RepresentsForest mk1.1.heap (fun _ : Fin 1 => 1) (UnionFind.init 1).uf := by
  refine ⟨rfl, fun _ _ _ => Subsingleton.elim _ _, fun i => ?_⟩
  fin_cases i
  exact ⟨(mk1.1.heap[1]?).get (by decide +kernel), (Option.some_get _).symm,
    by decide +kernel, by decide +kernel⟩

-- Negative witness 1: duplicate addresses (`addr 0 = addr 1`) fail `RepresentsForest`.
example : ¬RepresentsForest mk2.1.heap (fun _ : Fin 2 => 1) (UnionFind.init 2).uf := by
  intro h
  have := h.injective (a₁ := 0) (a₂ := 1) rfl
  exact absurd this (by decide)

-- Negative witness 2: wrong rank (`sentinelRec` has rank `77 ≠ 0`) fails `RepresentsForest`.
example : ¬RepresentsForest initState.heap (fun _ : Fin 1 => 0) (UnionFind.init 1).uf := by
  intro h
  obtain ⟨r, hr, _, hrk⟩ := h.node 0
  have h0 : r = sentinelRec := Option.some.inj (by simpa [initState] using hr.symm)
  have huf : (UnionFind.init 1).uf.rank (0 : Fin 1).val = 0 := by decide +kernel
  have h77 : r.data Field.rank = 77 := by rw [h0]; decide
  rw [h77, huf] at hrk
  exact absurd hrk (by decide)

/-! ### 5. Non-Vacuity Witnesses for Pointer-Machine & Compiled Word-RAM Theorems -/

private def sampleOps : List (PMOp 4) :=
  [.same 0 3, .union 0 1, .union 2 3, .union 1 3, .same 0 2, .union 0 3]

-- Pointer-machine end-to-end dynamic `makeSet` + Tarjan two-parameter bound witness.
example :
    ∃ s₁ s₂ opTime,
      MakeSetSeqExec mkProg 4 initState s₁ 20 ∧
      OpSeqExec (fun i : Fin 4 => 1 + i.val) dsProg sampleOps s₁ s₂
        [false, true, true, true, true, false] opTime ∧
      opTime ≤ 6 * (45 * Nat.inverseAckermannTwo 6 4 + 19) ∧
      s₂.heap[0]? = some sentinelRec ∧
      s₂.data (DataReg.clientData 0) = 99 := by
  obtain ⟨s₁, s₂, answers, opTime, hmk, hseq, hans, _, htime, _, _, hprior, hdata⟩ :=
    makeSet_then_disjointSetSeq_tarjan_two_param sampleOps initState
  have hans' : answers = [false, true, true, true, true, false] := hans.trans (by decide +kernel)
  subst hans'
  exact ⟨s₁, s₂, opTime, hmk, hseq, by simp [sampleOps] at htime; omega,
    hprior 0 (by decide), hdata 0⟩

-- Pointer-machine linear dense corollary witness (`4 * log₂ 4 = 8 ≤ 8` ops).
private def denseOps : List (PMOp 4) :=
  sampleOps ++ [.same 1 2, .same 0 3]

private theorem mk4_rep :
    RepresentsForest mk4.1.heap (fun i : Fin 4 => 1 + i.val) (UnionFind.init 4).uf := by
  refine ⟨rfl, fun i j h => Fin.ext (by omega), fun i => ?_⟩
  fin_cases i
  · exact ⟨(mk4.1.heap[1]?).get (by decide +kernel), (Option.some_get _).symm,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨(mk4.1.heap[2]?).get (by decide +kernel), (Option.some_get _).symm,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨(mk4.1.heap[3]?).get (by decide +kernel), (Option.some_get _).symm,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨(mk4.1.heap[4]?).get (by decide +kernel), (Option.some_get _).symm,
      by decide +kernel, by decide +kernel⟩

example :
    ∃ t answers totalTime,
      OpSeqExec (fun i : Fin 4 => 1 + i.val) dsProg denseOps mk4.1 t answers totalTime ∧
      totalTime ≤ 64 * 8 := by
  obtain ⟨t, answers, totalTime, hseq, _, htime, _⟩ :=
    disjointSetSeq_linear_of_dense denseOps mk4.1 (fun i : Fin 4 => 1 + i.val) mk4_rep
      (by decide)
  exact ⟨t, answers, totalTime, hseq, htime⟩

-- Per-operation worst-case logarithmic bound witness (`n = 4`).
example :
    ∃ t time, time ≤ 18 * Nat.log 2 4 + 28 ∧
      Cslib.PointerMachine.Executes dsProg
        { ((mk4.1.setPtr PtrReg.argX (some 1)).setPtr PtrReg.argY (some 4)).setData
            DataReg.tagAns 1 with pc := 0 } t time := by
  obtain ⟨t, time, htime, hexec, _⟩ := disjointSet_worstCase_bound
    { ((mk4.1.setPtr PtrReg.argX (some 1)).setPtr PtrReg.argY (some 4)).setData
        DataReg.tagAns 1 with pc := 0 }
    (fun i : Fin 4 => 1 + i.val) (UnionFind.init 4) mk4_rep (UnionFind.ValidRank.ofSize 4)
    (.union 0 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  exact ⟨t, time, htime, hexec⟩

private theorem initState_valid : initState.Valid := by
  refine ⟨fun r a ha => by fin_cases r <;> simp [initState] at ha, fun n hn f a ha => ?_⟩
  simp only [initState, List.mem_singleton] at hn
  subst hn
  have ha0 : a = 0 := by simpa [sentinelRec] using ha.symm
  subst ha0
  decide

private theorem initState_fits8 : Fits (scalars L).encode 8 initState := by
  refine ⟨by change Cslib.WordRAM.Fits 8 (nodeAddr L 1); decide,
    fun r => by fin_cases r <;> decide,
    fun n hn f => ?_⟩
  simp only [initState, List.mem_singleton] at hn
  subst hn
  fin_cases f <;> decide

-- End-to-end compiled standard word-RAM witness (`w = 8`, `extra = 1`, `regs = 1`, sentinel + 4
-- dynamic `makeSet` calls + 6 `{same, union}` ops on persistent word-RAM memory).
example :
    ∃ (y₁ y₂ : Cslib.WordRAM.Data (regCount L)) (mkSteps opSteps : ℕ),
      WordRAMMakeSetSeq 8 (makeSetProgram (extra := 1) (regs := 1)) 4
        (encodeState (scalars L).encode initState) y₁ mkSteps ∧
      WordRAMOpSeq 8 (fun i : Fin 4 => 1 + i.val)
        (disjointSetProgram (extra := 1) (regs := 1)) sampleOps y₁ y₂
        [false, true, true, true, true, false] opSteps ∧
      mkSteps ≤ 90 * 4 ∧
      opSteps ≤ 6 * (315 * Nat.inverseAckermannTwo 6 4 + 133) := by
  have hfinalFit : Cslib.WordRAM.Fits 8 (nodeAddr L (initState.heap.length + 4)) := by
    change Cslib.WordRAM.Fits 8 (nodeAddr L 5)
    decide
  obtain ⟨_, y₁, y₂, answers, mkSteps, opSteps, hmk, hseq, hans, _, hmkT, hopT, _, _, _, _⟩ :=
    makeSet_then_disjointSetSeq_wordRAM_tarjan_two_param (w := 8) sampleOps initState
      (encodeState (scalars L).encode initState) initState_valid
      (repr_encodeState (scalars L).encode initState) initState_fits8 hfinalFit
  have hans' : answers = [false, true, true, true, true, false] := hans.trans (by decide +kernel)
  subst hans'
  exact ⟨y₁, y₂, mkSteps, opSteps, hmk, hseq, hmkT, hopT⟩
