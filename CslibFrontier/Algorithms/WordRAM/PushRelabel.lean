/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.RelabelToFront
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relabel-to-Front Maximum Flow in `O(|V|³)` Word-RAM Time

Lowers the executable Goldberg–Tarjan relabel-to-front maximum-flow algorithm
(`Cslib.Algorithms.Lean.MaxFlow.relabelToFrontDense`, [GoldbergTarjan1988], Sections 3–4;
[CLRS2009], Sections 26.4–26.5) to the standard-basis word RAM (`Cslib.WordRAM.Basis.standard`),
proving `O(n³)` instruction bounds for both scalar maximum-flow value (`Program.ComputesInTime`)
and joint value + minimum `s`–`t` gap cut + maximum-flow matrix output
(`Program.ComputesListInTime`).

## Input, workspace layout, and word bound

An instance (`Cslib.Algorithms.WordRAM.PushRelabel.Instance`) specifies `n : ℕ`, terminals
`s t : Fin n`, and an `n × n` integer capacity matrix `cap : Fin n → Fin n → ℕ`. Its word-list
encoding `Instance.encode` (`n :: s :: t :: flattenMatrix cap`, length `3 + n * n`) stores `n`, `s`,
`t` at addresses `1, 2, 3` and `cap u v` at `4 + u * n + v`.

For `s ≠ t`, the structured solver `solver` allocates contiguous arrays past the input:
* `baseF = 4 + n * n`: current preflow matrix `flow[u, v] ≤ maxCap` (`n * n` words);
* `baseE = 4 + 2 * n * n`: vertex excesses `(excess v).toNat ≤ n * maxCap` for `v ≠ s` (`n` words);
* `baseH = 4 + 2 * n * n + n`: vertex heights `height[v] ≤ 2 * n - 1` (`n` words);
* `baseC = 4 + 2 * n * n + 2 * n`: current-arc scan indices `cur[v] ≤ n` (`n` words);
* `baseO = 4 + 2 * n * n + 3 * n`: active-list vertex order `done ++ todo` (`n - 2` words);
* `outBase = 4 + 2 * n * n + 4 * n`: list output `[1 + n + n², value, cut[0..n), flow[0..n²)]`.

Every array address, counter, height, capacity, residual capacity (`≤ 2 * maxCap`), excess
(`≤ n * maxCap`), and flow value fits below `Instance.wordBound`, i.e. `O(log n + log maxCap)`
word width (`w = O(log n + log maxCap)`). Both inner `discharge` and outer move-to-front loops
execute via `ExecWithin.loop_potential` against the `PushRelabel` operation run and pure state
potentials `curPotential` and `rtfMeasure` of `RelabelToFront`, paying `O(1)` per push, vertex-list
step, and current-arc advance and `O(n)` per relabel scan/list-shift, yielding total time
`prTime n = 720 * n ^ 3 + 40` (`O(n³)`).

## Main definitions

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.toNetwork`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxCap`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.answerWords`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.encode`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.prTime`,
  `Cslib.Algorithms.WordRAM.PushRelabel.outBase`,
  `Cslib.Algorithms.WordRAM.PushRelabel.acc`,
  `Cslib.Algorithms.WordRAM.PushRelabel.solver`,
  `Cslib.Algorithms.WordRAM.PushRelabel.program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.flowProgram`: `O(n³)` instruction budget, output
  registers (`14` and `31`), structured solver, list-output flat program (value, minimum gap
  cut, and flow), and scalar flow-value flat program over `Basis.standard`.

## Main results

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMaxFlow_out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMinCut_out`: maximum-flow and minimum-cut
  correctness of `inst.out` when `inst.s ≠ inst.t`.
* `Cslib.Algorithms.WordRAM.PushRelabel.program_spec`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesListInTime_pushRelabel`: `O(n³)` list execution
  (`Program.ComputesListInTime`) outputting `inst.answerWords` at any width admitting
  `inst.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.executes_maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesInTime_maxFlowValue`: `O(n³)` scalar execution
  (`Program.ComputesInTime`) returning `inst.maxFlowValue`.
* `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_flowProgram`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_flowProgram`: width-independence and determinism.

## References

* [A. V. Goldberg and R. E. Tarjan,
  *A New Approach to the Maximum-Flow Problem*][GoldbergTarjan1988]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.PushRelabel

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront

/-! ### Problem instances, encodings, and pure-specification bridges -/

/-- An instance of the integral maximum-flow / minimum `s`–`t` cut problem on `Fin n`. -/
structure Instance where
  /-- Number of vertices. -/
  n : ℕ
  /-- Source vertex. -/
  s : Fin n
  /-- Sink vertex. -/
  t : Fin n
  /-- Nonnegative integral arc capacity matrix. -/
  cap : Fin n → Fin n → ℕ

namespace Instance

/-- Flow network corresponding to `inst`. -/
def toNetwork (inst : Instance) : Network (Fin inst.n) where
  cap := inst.cap
  s := inst.s
  t := inst.t

/-- Maximum single-arc capacity in `inst`. -/
def maxCap (inst : Instance) : ℕ :=
  Finset.univ.sup fun p : Fin inst.n × Fin inst.n => inst.cap p.1 p.2

theorem cap_le_maxCap (inst : Instance) (u v : Fin inst.n) : inst.cap u v ≤ inst.maxCap :=
  Finset.le_sup (f := fun p : Fin inst.n × Fin inst.n => inst.cap p.1 p.2)
    (Finset.mem_univ (u, v))

private theorem n_pos (inst : Instance) : 0 < inst.n :=
  inst.s.pos

/-- Canonical pure relabel-to-front output on `inst`. -/
def out (inst : Instance) : RelabelToFrontOutput inst.toNetwork :=
  relabelToFrontDense inst.toNetwork

/-- Optimal integer maximum-flow value as a natural number. -/
def maxFlowValue (inst : Instance) : ℕ :=
  inst.out.flow.value.toNat

/-- Encoded output word list `[maxFlowValue, cutIndicators..., flowMatrix...]`: length
`1 + n + n * n`, where entry `1 + v` is `1` iff `v ∈ inst.out.cut` and entry
`1 + n + u * n + v` is `inst.out.flow u v`. -/
def answerWords (inst : Instance) : List ℕ :=
  inst.maxFlowValue ::
    ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0) ++
      (List.finRange inst.n).flatMap fun u =>
        (List.finRange inst.n).map fun v => inst.out.flow u v)

/-- Word-RAM input encoding `n :: s :: t :: flattenMatrix cap`, of length `3 + n * n`. -/
def encode (inst : Instance) : List ℕ :=
  inst.n :: inst.s.val :: inst.t.val ::
    (List.finRange inst.n).flatMap fun u =>
      (List.finRange inst.n).map fun v => inst.cap u v

/-- Word-size envelope (`O(n² + n * maxCap)`), so `w = O(log n + log maxCap)` suffices. -/
def wordBound (inst : Instance) : ℕ :=
  4 * inst.n * inst.n + 10 * inst.n + 2 * (inst.n + 1) * inst.maxCap + 16

theorem isMaxFlow_out (inst : Instance) (hst : inst.s ≠ inst.t) :
    inst.out.flow.IsMaxFlow :=
  (relabelToFrontDense_correct (N := inst.toNetwork) hst).1

theorem isMinCut_out (inst : Instance) (hst : inst.s ≠ inst.t) :
    inst.toNetwork.IsMinCut inst.out.cut :=
  (relabelToFrontDense_correct (N := inst.toNetwork) hst).2.1

theorem natCast_maxFlowValue (inst : Instance) :
    (inst.maxFlowValue : ℤ) = inst.out.flow.value := by
  unfold maxFlowValue
  by_cases hst : inst.s = inst.t
  · simp [out, relabelToFrontDense, relabelToFront, relabelToFrontWith, hst, toNetwork,
      Network.Flow.value, Network.Flow.netOut, Network.Flow.zero]
  · obtain ⟨_, _, hval, _⟩ := relabelToFrontDense_correct (N := inst.toNetwork) hst
    rw [out, hval]
    exact Int.toNat_of_nonneg (Int.natCast_nonneg _)

theorem maxFlowValue_le (inst : Instance) :
    inst.maxFlowValue ≤ inst.n * inst.maxCap := by
  have hcast := inst.natCast_maxFlowValue
  have h1 : (∑ v : Fin inst.n, (inst.out.flow inst.s v : ℤ)) ≤ inst.n * inst.maxCap := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      Int.ofNat_le.mpr ((inst.out.flow.le_cap inst.s v).trans (inst.cap_le_maxCap inst.s v))
  have h2 : (0 : ℤ) ≤ ∑ u : Fin inst.n, (inst.out.flow u inst.s : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold Network.Flow.value Network.Flow.netOut at hcast
  change _ = (∑ v, (inst.out.flow inst.s v : ℤ)) - ∑ u, (inst.out.flow u inst.s : ℤ) at hcast
  omega

theorem length_answerWords (inst : Instance) :
    inst.answerWords.length = 1 + inst.n + inst.n * inst.n := by
  rw [answerWords, List.length_cons, List.length_append, List.length_map,
    List.length_flatMap_of_forall_length_eq (k := inst.n) (fun _ _ => by simp),
    List.length_finRange]
  omega

private theorem init_mem_n {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 1 = inst.n := rfl

private theorem init_mem_s {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 2 = inst.s.val := rfl

private theorem init_mem_t {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 3 = inst.t.val := rfl

private theorem init_mem_cap {r : ℕ} (inst : Instance) (u v : Fin inst.n) :
    (Data.init inst.encode : Data r).mem (4 + (u.val * inst.n + v.val)) = inst.cap u v := by
  simpa [encode] using Data.init_mem_flatMap_finRange (r := r) [inst.n, inst.s.val, inst.t.val]
    (fun u' v' => inst.cap u' v') u v

theorem inputFits_encode (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    InputFits w inst.encode := by
  refine InputFits.flatMap_finRange [inst.n, inst.s.val, inst.t.val]
    (fun u v => inst.cap u v)
    (hw.of_le (by
      unfold wordBound
      dsimp only [List.length]; nlinarith [inst.n_pos])) ?_
    fun u v => hw.of_le (by
      unfold wordBound
      nlinarith [inst.cap_le_maxCap u v, inst.n_pos])
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hw.of_le (by unfold wordBound; nlinarith [inst.n_pos])
  · exact hw.of_le (by have := inst.s.isLt; unfold wordBound; omega)
  · exact hw.of_le (by have := inst.t.isLt; unfold wordBound; omega)

end Instance

/-- Explicit `O(n³)` instruction-count bound for Word-RAM relabel-to-front. -/
def prTime (n : ℕ) : ℕ :=
  720 * n ^ 3 + 40

/-- Register holding the base output address `[len, maxFlowValue, cut..., flow...]`. -/
abbrev outBase : Fin 32 := 14

/-- Output accumulator register holding `maxFlowValue`. -/
abbrev acc : Fin 32 := 31

end Cslib.Algorithms.WordRAM.PushRelabel

end

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront

/-! ### Register layout and structured Word-RAM solver -/

private abbrev zero : Fin 32 := 0
private abbrev one : Fin 32 := 1
private abbrev rn : Fin 32 := 2
private abbrev rs : Fin 32 := 3
private abbrev rt : Fin 32 := 4
private abbrev rnn : Fin 32 := 5
private abbrev rTwoN : Fin 32 := 6
private abbrev rLim : Fin 32 := 7
private abbrev rCapBase : Fin 32 := 8
private abbrev baseF : Fin 32 := 9
private abbrev baseE : Fin 32 := 10
private abbrev baseH : Fin 32 := 11
private abbrev baseC : Fin 32 := 12
private abbrev baseO : Fin 32 := 13
private abbrev rTwo : Fin 32 := 15

private abbrev rPos : Fin 32 := 16
private abbrev rU : Fin 32 := 17
private abbrev rRel : Fin 32 := 18
private abbrev rCur : Fin 32 := 19
private abbrev rEx : Fin 32 := 20
private abbrev rHU : Fin 32 := 21
private abbrev rIdx : Fin 32 := 22
private abbrev rMinH : Fin 32 := 23
private abbrev rDelta : Fin 32 := 24
private abbrev rRc : Fin 32 := 25
private abbrev rRev : Fin 32 := 26
private abbrev rAddr : Fin 32 := 27
private abbrev rAddr2 : Fin 32 := 28
private abbrev rVal : Fin 32 := 29
private abbrev rVal2 : Fin 32 := 30

private def setupCode : Code .standard 32 :=
  ram[
    zero ← #0;
    one ← #1;
    rTwo ← #2;
    rCapBase ← #4;
    rn ← *one;
    rs ← *rTwo;
    rAddr ← #3;
    rt ← *rAddr;
    rnn ← rn * rn;
    rTwoN ← rTwo * rn;
    if rs = rt then [ rLim ← zero ] else [ rLim ← rn - rTwo ];
    baseF ← rCapBase + rnn;
    baseE ← baseF + rnn;
    baseH ← baseE + rn;
    baseC ← baseH + rn;
    baseO ← baseC + rn;
    outBase ← baseO + rn
  ]

private def zeroOutPfx : Code .standard 32 :=
  ram[
    rVal ← rn + rnn; rVal ← rVal + one; *outBase ← rVal;
    rAddr ← outBase + one; *rAddr ← zero;
    rAddr2 ← outBase + rTwo; rVal2 ← rn + rnn
  ]

private def zeroOutCode : Code .standard 32 :=
  (zeroOutPfx.seq (fillConst rAddr2 rVal2 zero one rIdx rAddr)).seq (ram[ acc ← zero ])

private def saturateBody : Code .standard 32 :=
  ram[
    rVal ← rAddr2 + rIdx;
    rAddr ← rCapBase + rVal; rVal2 ← *rAddr;
    rAddr ← baseF + rVal; *rAddr ← rVal2;
    if rIdx = rs then [ rVal ← rVal ] else [ rAddr ← baseE + rIdx; *rAddr ← rVal2 ];
    rIdx ← rIdx + one
  ]

private def buildOrderBody : Code .standard 32 :=
  ram[
    if rIdx = rs then [ rVal ← rVal ] else [
      if rIdx = rt then [ rVal ← rVal ] else [
        rAddr ← baseO + rPos; *rAddr ← rIdx; rPos ← rPos + one
      ]
    ];
    rIdx ← rIdx + one
  ]

private def initPrefix1 : Code .standard 32 :=
  ram[ rVal ← rnn + rTwoN; rVal ← rVal + rn ]

private def initMid : Code .standard 32 :=
  ram[
    rAddr ← baseH + rs; *rAddr ← rn;
    rAddr2 ← rs * rn;
    rIdx ← zero
  ]

private def initNonTermCode : Code .standard 32 :=
  (initPrefix1.seq (fillConst baseF rVal zero one rIdx rAddr)).seq
    (initMid.seq ((Code.loop (.lt rIdx rn) saturateBody).seq
      ((ram[ rPos ← zero; rIdx ← zero ]).seq
        ((Code.loop (.lt rIdx rn) buildOrderBody).seq (ram[ rPos ← zero ])))))

private def relabelBody : Code .standard 32 :=
  ram[
    rAddr ← rU * rn; rAddr ← rAddr + rIdx;
    rAddr2 ← rCapBase + rAddr; rRc ← *rAddr2;
    rAddr2 ← baseF + rAddr; rVal ← *rAddr2;
    rRc ← rRc - rVal;
    rAddr ← rIdx * rn; rAddr ← rAddr + rU; rAddr ← baseF + rAddr;
    rVal ← *rAddr; rRc ← rRc + rVal;
    if zero < rRc then [
      rAddr ← baseH + rIdx; rVal ← *rAddr;
      if rVal < rMinH then [ rMinH ← rVal ] else [ rVal ← rVal ]
    ] else [ rVal ← rVal ];
    rIdx ← rIdx + one
  ]

private def relabelTail : Code .standard 32 :=
  ram[
    rHU ← rMinH + one;
    rAddr ← baseH + rU; *rAddr ← rHU;
    rAddr ← baseC + rU; *rAddr ← zero;
    rCur ← zero;
    rRel ← one
  ]

private def relabelCode : Code .standard 32 :=
  (ram[ rMinH ← rTwoN; rIdx ← zero ]).seq ((Code.loop (.lt rIdx rn) relabelBody).seq relabelTail)

private def resCapCode : Code .standard 32 :=
  ram[
    rAddr ← rU * rn; rAddr ← rAddr + rCur;
    rAddr2 ← rCapBase + rAddr; rRc ← *rAddr2;
    rAddr2 ← baseF + rAddr; rVal ← *rAddr2;
    rRc ← rRc - rVal;
    rAddr ← rCur * rn; rAddr ← rAddr + rU;
    rAddr2 ← baseF + rAddr; rVal ← *rAddr2;
    rRc ← rRc + rVal
  ]

private def admissibleTail : Code .standard 32 :=
  ram[
    if zero < rRc then [
      rAddr ← baseH + rCur; rVal ← *rAddr; rVal2 ← rVal + one;
      if rHU = rVal2 then [ rVal2 ← one ] else [ rVal2 ← zero ]
    ] else [ rVal2 ← zero ]
  ]

private def admissibleCode : Code .standard 32 :=
  resCapCode.seq admissibleTail

private def pushDeltaCode : Code .standard 32 :=
  ram[ if rEx < rRc then [ rDelta ← rEx ] else [ rDelta ← rRc ] ]

private def pushMid1 : Code .standard 32 :=
  ram[
    rAddr2 ← rCur * rn; rAddr2 ← rAddr2 + rU; rAddr2 ← baseF + rAddr2;
    rVal ← *rAddr2
  ]

private def pushRevCode : Code .standard 32 :=
  ram[ if rDelta < rVal then [ rRev ← rDelta ] else [ rRev ← rVal ] ]

private def pushMid2 : Code .standard 32 :=
  ram[
    rVal ← rVal - rRev; *rAddr2 ← rVal;
    rVal2 ← rDelta - rRev;
    rAddr ← rU * rn; rAddr ← rAddr + rCur; rAddr ← baseF + rAddr;
    rVal ← *rAddr; rVal ← rVal + rVal2; *rAddr ← rVal;
    rEx ← rEx - rDelta;
    rAddr ← baseE + rU; *rAddr ← rEx
  ]

private def pushPart1 : Code .standard 32 :=
  pushDeltaCode.seq (pushMid1.seq (pushRevCode.seq pushMid2))

private def pushTail : Code .standard 32 :=
  ram[
    if rCur = rs then [ rVal ← rVal ] else [
      rAddr ← baseE + rCur; rVal ← *rAddr; rVal ← rVal + rDelta; *rAddr ← rVal
    ]
  ]

private def pushBody : Code .standard 32 :=
  pushPart1.seq pushTail

private def advanceCode : Code .standard 32 :=
  ram[ rCur ← rCur + one; rAddr ← baseC + rU; *rAddr ← rCur ]

private def dischargeElse : Code .standard 32 :=
  admissibleCode.seq (Code.branch (.eq rVal2 one) pushBody advanceCode)

private def dischargeBody : Code .standard 32 :=
  Code.branch (.eq rCur rn) relabelCode dischargeElse

private def dischargeInit : Code .standard 32 :=
  ram[
    rRel ← zero;
    rAddr ← baseE + rU; rEx ← *rAddr;
    rAddr ← baseH + rU; rHU ← *rAddr;
    rAddr ← baseC + rU; rCur ← *rAddr
  ]

private def dischargeCode : Code .standard 32 :=
  dischargeInit.seq (Code.loop (.lt zero rEx) dischargeBody)

private def shiftOrderBody : Code .standard 32 :=
  ram[
    rVal ← rIdx - one;
    rAddr ← baseO + rVal; rVal2 ← *rAddr;
    rAddr ← baseO + rIdx; *rAddr ← rVal2;
    rIdx ← rVal
  ]

private def shiftOrderTail : Code .standard 32 :=
  ram[ *baseO ← rU; rPos ← one ]

private def shiftOrderCode : Code .standard 32 :=
  (ram[ rIdx ← rPos ]).seq ((Code.loop (.lt zero rIdx) shiftOrderBody).seq shiftOrderTail)

private def outerBranch : Code .standard 32 :=
  Code.branch (.eq rRel one) shiftOrderCode (ram[ rPos ← rPos + one ])

private def outerBody : Code .standard 32 :=
  (ram[ rAddr ← baseO + rPos; rU ← *rAddr ]).seq (dischargeCode.seq outerBranch)

private def outerCode : Code .standard 32 :=
  Code.loop (.lt rPos rLim) outerBody

private def scanGapInner : Code .standard 32 :=
  ram[
    rAddr ← baseH + rIdx; rVal ← *rAddr;
    if rVal = rCur then [ rRel ← one ] else [ rVal ← rVal ];
    rIdx ← rIdx + one
  ]

private def writeCutBody : Code .standard 32 :=
  ram[
    rAddr ← baseH + rIdx; rVal ← *rAddr;
    rAddr2 ← outBase + rTwo; rAddr2 ← rAddr2 + rIdx;
    if rMinH < rVal then [ *rAddr2 ← one ] else [ *rAddr2 ← zero ];
    rIdx ← rIdx + one
  ]

private def copyFlowBody : Code .standard 32 :=
  ram[
    rAddr ← baseF + rIdx; rVal ← *rAddr;
    rAddr2 ← outBase + rTwo; rAddr2 ← rAddr2 + rn; rAddr2 ← rAddr2 + rIdx;
    *rAddr2 ← rVal;
    rIdx ← rIdx + one
  ]

private def gapTail : Code .standard 32 :=
  ram[
    if rRel = zero then [ rMinH ← rCur ] else [ rVal ← rVal ];
    rCur ← rCur - one
  ]

private def gapOuterBody : Code .standard 32 :=
  (ram[ rRel ← zero; rIdx ← zero ]).seq ((Code.loop (.lt rIdx rn) scanGapInner).seq gapTail)

private def cutPfx : Code .standard 32 :=
  ram[
    rAddr ← baseE + rt; acc ← *rAddr;
    rMinH ← rn;
    rCur ← rn - one
  ]

private def cutHdr : Code .standard 32 :=
  ram[
    rVal ← rn + rnn; rVal ← rVal + one; *outBase ← rVal;
    rAddr ← outBase + one; *rAddr ← acc; rIdx ← zero
  ]

private def cutAndOutputCode : Code .standard 32 :=
  cutPfx.seq ((Code.loop (.lt zero rCur) gapOuterBody).seq
    (cutHdr.seq ((Code.loop (.lt rIdx rn) writeCutBody).seq
      ((ram[ rIdx ← zero ]).seq (Code.loop (.lt rIdx rnn) copyFlowBody)))))

/-- Structured standard-basis Word-RAM relabel-to-front solver: writes
`[1 + n + n², maxFlowValue, cut..., flow...]` starting at `outBase` and leaves `maxFlowValue` in
register `acc` (`31`). -/
def solver : Code .standard 32 :=
  setupCode.seq (Code.branch (.eq rs rt) zeroOutCode
    (initNonTermCode.seq (outerCode.seq cutAndOutputCode)))

/-- Flat Word-RAM relabel-to-front program computing `inst.answerWords` (`[maxFlowValue,
cutIndicators..., flowMatrix...]`) via `ExecutesList`. -/
def program : Program .standard 32 :=
  solver.program outBase

/-- Flat Word-RAM relabel-to-front program computing scalar `inst.maxFlowValue` in register `acc`
via `Executes`. -/
def flowProgram : Program .standard 32 :=
  solver.program acc

/-! ### Helper bridges between `tabulate` and `id` in `RelabelToFront` -/

section Helpers

private theorem getElem_flatMap_finRange {n : ℕ} (f : Fin n → Fin n → ℕ) (u v : Fin n)
    (h : u.val * n + v.val <
      ((List.finRange n).flatMap fun a => (List.finRange n).map (f a)).length) :
    ((List.finRange n).flatMap fun a => (List.finRange n).map (f a))[u.val * n + v.val]'h =
      f u v := by
  have hget := List.getD_flatMap_ofFn f 0 u v
  simp only [List.ofFn_eq_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some] at hget
  exact hget

private theorem dischargeLoop_tabulate {n : ℕ} {N : Network (Fin n)} (adj : Fin n → List (Fin n))
    (u : Fin n) :
    ∀ (fuel : ℕ) (s : CAState N),
      dischargeLoop adj tabulateCA u fuel s = dischargeLoop adj id u fuel s
  | 0, _ => by
    unfold dischargeLoop
    split_ifs <;> rfl
  | fuel + 1, s => by
    rw [dischargeLoop.eq_def (norm := tabulateCA), dischargeLoop.eq_def (norm := id)]
    dsimp only
    split_ifs with hact
    · cases s.cur u with
      | nil => simp only [id_eq, tabulateCA_eq, dischargeLoop_tabulate adj u fuel]
      | cons v vs =>
        dsimp only
        split_ifs <;>
          simp only [id_eq, tabulateCA_eq, dischargeLoop_tabulate adj u fuel]
    · rfl

private theorem rtfLoop_tabulate {n : ℕ} {N : Network (Fin n)} (adj : Fin n → List (Fin n)) :
    ∀ (fuel : ℕ) (st : RTFState N),
      rtfLoop adj tabulateCA tabulateRTF fuel st = rtfLoop adj id id fuel st
  | fuel, st => by
    rw [rtfLoop.eq_def (caNorm := tabulateCA), rtfLoop.eq_def (caNorm := id)]
    dsimp only
    cases htodo : st.todo with
    | nil => rfl
    | cons u rest =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
        dsimp only
        have hdis : discharge adj tabulateCA u st.ca = discharge adj id u st.ca :=
          dischargeLoop_tabulate adj u _ st.ca
        rw [hdis]
        simp only [id_eq, tabulateRTF_eq, rtfLoop_tabulate adj fuel]

private theorem out_eq_id (inst : Instance) (hst : inst.s ≠ inst.t) :
    inst.out = relabelToFrontWith inst.toNetwork (nonTermFin inst.toNetwork)
      (defaultAdj inst.n) id id := by
  have hst' : inst.toNetwork.s ≠ inst.toNetwork.t := hst
  unfold Instance.out relabelToFrontDense relabelToFront relabelToFrontWith
  rw [ite_eq_right hst', ite_eq_right hst', rtfLoop_tabulate]

private theorem out_eq_ofState (inst : Instance) (hst : inst.s ≠ inst.t) :
    let r := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
      (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork))
    inst.out = RelabelToFrontOutput.ofState r.1 r.2 := by
  have hst' : inst.toNetwork.s ≠ inst.toNetwork.t := hst
  rw [out_eq_id inst hst]
  unfold relabelToFrontWith
  rw [ite_eq_right hst']

private theorem two_le_n_of_ne (inst : Instance) (hst : inst.s ≠ inst.t) : 2 ≤ inst.n := by
  simpa [Finset.card_pair hst] using Finset.card_le_univ ({inst.s, inst.t} : Finset (Fin inst.n))

private theorem drop_finRange_eq_cons {n k : ℕ} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp [hk]), List.getElem_finRange]
  simp

private theorem drop_finRange_eq_nil {n : ℕ} :
    (List.finRange n).drop n = [] :=
  List.drop_of_length_le (by simp)

private theorem preflow_excess_le (inst : Instance) (f : inst.toNetwork.Preflow)
    (v : Fin inst.n) (hvs : v ≠ inst.s) : (f.excess v).toNat ≤ inst.n * inst.maxCap := by
  have hnonneg : 0 ≤ f.excess v := f.excess_nonneg hvs
  have hin : ∑ u : Fin inst.n, (f u v : ℤ) ≤ inst.n * inst.maxCap := by
    simpa using Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Int.ofNat_le.mpr ((f.le_cap u v).trans (inst.cap_le_maxCap u v))
  have hout : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f v w : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  unfold Preflow.excess at hnonneg ⊢
  omega

private theorem resCap_le_two_maxCap (inst : Instance) (f : inst.toNetwork.Preflow)
    (u v : Fin inst.n) : f.resCap u v ≤ 2 * inst.maxCap := by
  rw [two_mul]
  exact (f.resCap_le_cap_add_cap u v).trans
    (Nat.add_le_add (inst.cap_le_maxCap u v) (inst.cap_le_maxCap v u))

private theorem initial_excess_eq (inst : Instance) (v : Fin inst.n) (hvs : v ≠ inst.s) :
    (Preflow.initial inst.toNetwork).excess v = inst.cap inst.s v := by
  unfold Preflow.excess Preflow.initial
  rw [Finset.sum_eq_single inst.toNetwork.s (fun _ _ hu => by simp [hu])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_zero fun _ _ => by simp [show v ≠ inst.toNetwork.s from hvs]]
  simp [Instance.toNetwork]

private theorem excess_sink_eq_value (inst : Instance) (f : inst.toNetwork.Preflow)
    (hst : inst.s ≠ inst.t) (hz : ∀ v, v ≠ inst.s → v ≠ inst.t → f.excess v = 0) :
    (f.toFlow hz).value = f.excess inst.t := by
  have hsum : ∑ v : Fin inst.n, f.excess v = 0 := by
    unfold Preflow.excess
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    omega
  rw [Fintype.sum_eq_add inst.s inst.t hst fun v hv => hz v hv.1 hv.2] at hsum
  unfold Preflow.excess at hsum
  unfold Network.Flow.value Network.Flow.netOut Preflow.excess
  change (∑ w : Fin inst.n, (f inst.s w : ℤ)) - ∑ u : Fin inst.n, (f u inst.s : ℤ) = _
  omega

private theorem rtfInv_length_eq {inst : Instance} {st : RTFState inst.toNetwork}
    (hinv : RTFInv (defaultAdj inst.n) st) (hst : inst.s ≠ inst.t) :
    (st.done ++ st.todo).length = inst.n - 2 := by
  have hfs : (st.done ++ st.todo).toFinset = (Finset.univ.erase inst.s).erase inst.t := by
    ext v
    have hm : v ∈ st.done ++ st.todo ↔ v ≠ inst.s ∧ v ≠ inst.t := hinv.mem_iff v
    simpa [and_comm] using hm
  rw [← List.toFinset_card_of_nodup hinv.nodup, hfs,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem gapLevel_minimal {V : Type*} [Fintype V] {h : V → ℕ} {j : ℕ}
    (hj0 : 0 < j) (hjn : j < Fintype.card V) (hj : ∀ v, h v ≠ j) :
    gapLevel h ≤ j := by
  unfold gapLevel
  cases hfind : (List.range (Fintype.card V)).find? (fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) with
  | none =>
    exact absurd (decide_eq_true ⟨hj0, hj⟩)
      (List.find?_eq_none.mp hfind j (List.mem_range.mpr hjn))
  | some g =>
    simp only [Option.getD_some]
    obtain ⟨_, i, _, hig, hbef⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hi_eq : i = g := by simpa using hig
    subst hi_eq
    by_contra hlt
    have hj_lt : j < i := by omega
    simpa [hj0, hj] using hbef j hj_lt

private theorem outputList_eq_answerWords (inst : Instance) (mem : ℕ → ℕ)
    (hlen : mem (4 + 2 * inst.n * inst.n + 4 * inst.n) = 1 + inst.n + inst.n * inst.n)
    (hval : mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 1) = inst.maxFlowValue)
    (hcut : ∀ v : Fin inst.n,
      mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + v.val) =
        if v ∈ inst.out.cut then 1 else 0)
    (hflow : ∀ u v : Fin inst.n,
      mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + inst.n + (u.val * inst.n + v.val)) =
        inst.out.flow u v) :
    outputList mem (4 + 2 * inst.n * inst.n + 4 * inst.n) = inst.answerWords := by
  have hn := inst.n_pos
  rw [outputList_eq_iff, Instance.answerWords, ← Instance.answerWords]
  refine ⟨hlen.trans inst.length_answerWords.symm, ?_⟩
  rw [Instance.answerWords, Block.holdsList_cons_iff, Block.holdsList_append_iff]
  refine ⟨hval, fun i => ?_, fun i => ?_⟩
  · have hi : i.val < inst.n := by simpa using i.isLt
    change mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 1 + 1 + i.val) = _
    simpa [Nat.add_assoc, hi] using hcut ⟨i.val, hi⟩
  · have hi : i.val < inst.n * inst.n := by
      have hlen_fl :
          ((List.finRange inst.n).flatMap fun a =>
            (List.finRange inst.n).map fun b => inst.out.flow a b).length = inst.n * inst.n := by
        rw [List.length_flatMap_of_forall_length_eq (k := inst.n) (fun _ _ => by simp),
          List.length_finRange]
      simpa only [hlen_fl] using i.isLt
    let u : Fin inst.n := ⟨i.val / inst.n, Nat.div_lt_of_lt_mul hi⟩
    let v : Fin inst.n := ⟨i.val % inst.n, Nat.mod_lt _ hn⟩
    have hk : u.val * inst.n + v.val = i.val := by
      simpa [u, v, Nat.mul_comm] using Nat.div_add_mod i.val inst.n
    have haddr : 4 + 2 * inst.n * inst.n + 4 * inst.n + 1 + 1 +
        ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0)).length + i.val =
        4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + inst.n + (u.val * inst.n + v.val) := by
      simp only [List.length_map, List.length_finRange]; omega
    change mem _ = _
    rw [haddr, hflow u v]
    have hget := getElem_flatMap_finRange (fun a b => inst.out.flow a b) u v (hk ▸ i.isLt)
    exact (hget.symm).trans (getElem_congr_idx hk)

end Helpers


/-! ### Machine state invariants and representation uniqueness -/

section Invariants

/-- Fixed registers and untouched capacity-matrix memory `[0, 4 + n * n)` maintained after
`setupCode`. -/
private structure CtxInv (inst : Instance) (x : Data 32) : Prop where
  hzero : x.regs zero = 0
  hone : x.regs one = 1
  hrTwo : x.regs rTwo = 2
  hrn : x.regs rn = inst.n
  hrs : x.regs rs = inst.s.val
  hrt : x.regs rt = inst.t.val
  hrnn : x.regs rnn = inst.n * inst.n
  hrTwoN : x.regs rTwoN = 2 * inst.n
  hrLim : x.regs rLim = if inst.s = inst.t then 0 else inst.n - 2
  hrCapBase : x.regs rCapBase = 4
  hbaseF : x.regs baseF = 4 + inst.n * inst.n
  hbaseE : x.regs baseE = 4 + 2 * inst.n * inst.n
  hbaseH : x.regs baseH = 4 + 2 * inst.n * inst.n + inst.n
  hbaseC : x.regs baseC = 4 + 2 * inst.n * inst.n + 2 * inst.n
  hbaseO : x.regs baseO = 4 + 2 * inst.n * inst.n + 3 * inst.n
  houtBase : x.regs outBase = 4 + 2 * inst.n * inst.n + 4 * inst.n
  mem_input : ∀ a < 4 + inst.n * inst.n, x.mem a = (Data.init inst.encode : Data 32).mem a

private theorem CtxInv.cap_eq {inst : Instance} {x : Data 32} (hx : CtxInv inst x)
    (u v : Fin inst.n) : x.mem (4 + (u.val * inst.n + v.val)) = inst.cap u v := by
  have huv : u.val * inst.n + v.val < inst.n * inst.n := by nlinarith [u.isLt, v.isLt]
  rw [hx.mem_input _ (by omega)]
  exact inst.init_mem_cap u v

private theorem fits_of_addr {inst : Instance} {w a : ℕ} (hw : Fits w inst.wordBound)
    (ha : a ≤ 4 * inst.n * inst.n + 10 * inst.n + 16) : Fits w a :=
  hw.of_le (by unfold Instance.wordBound; omega)

private theorem fits_of_val {inst : Instance} {w v : ℕ} (hw : Fits w inst.wordBound)
    (hv : v ≤ 2 * (inst.n + 1) * inst.maxCap) : Fits w v :=
  hw.of_le (by unfold Instance.wordBound; omega)

private theorem fits_val_of_le_two_maxCap {inst : Instance} {w v : ℕ} (hw : Fits w inst.wordBound)
    (hv : v ≤ 2 * inst.maxCap) : Fits w v :=
  fits_of_val hw (hv.trans (Nat.mul_le_mul_right _ (by lia)))

private theorem fits_val_of_le_n_maxCap {inst : Instance} {w v : ℕ} (hw : Fits w inst.wordBound)
    (hv : v ≤ inst.n * inst.maxCap) : Fits w v :=
  fits_of_val hw (hv.trans (Nat.mul_le_mul_right _ (by lia)))

private theorem fits_resCap {inst : Instance} {w : ℕ} (hw : Fits w inst.wordBound)
    (f : inst.toNetwork.Preflow) (u v : Fin inst.n) :
    Fits w (inst.cap u v - f u v) ∧ Fits w (f.resCap u v) :=
  ⟨fits_val_of_le_two_maxCap hw
      ((Nat.sub_le _ _).trans ((inst.cap_le_maxCap u v).trans (by lia))),
    fits_val_of_le_two_maxCap hw (resCap_le_two_maxCap inst f u v)⟩

private theorem outerPot_step_le (n o₁ o₂ p₁ p₂ m₁ m₂ r₁ r₂ do' dr T_br : ℕ)
    (ho : o₁ = do' + o₂) (hp : p₂ ≤ p₁) (hm : m₂ + 1 ≤ m₁) (hr : r₁ = dr + r₂)
    (hT : T_br ≤ 3 + (8 * n + 7) * dr) :
    56 * o₂ + 32 * p₂ + 22 * m₂ + (33 * n + 38) * r₂ +
        (2 + (2 + 56 * do' + 32 * (p₁ - p₂) + (25 * n + 30) * dr + 9 + T_br)) ≤
      56 * o₁ + 32 * p₁ + 22 * m₁ + (33 * n + 38) * r₁ := by
  nlinarith [Nat.sub_add_cancel hp]

private theorem outerPot_init_le (n ops pot meas rel : ℕ)
    (hrel : rel ≤ 2 * n ^ 2) (hpot : pot ≤ 2 * n ^ 3) (hmeas : meas ≤ 2 * n ^ 3)
    (hops : ops ≤ 4 * n ^ 3) :
    56 * ops + 32 * pot + 22 * meas + (33 * n + 38) * rel + 2 ≤
      590 * n ^ 3 + 76 * n ^ 2 + 2 := by
  nlinarith

private theorem two_mul_sq (n : ℕ) : 2 * n * n = n * n + n * n := by
  ring

private theorem four_mul_sq (n : ℕ) : 4 * n * n = n * n + n * n + n * n + n * n := by
  ring

private theorem min_reg_exec {r : ℕ} {w : ℕ} (c a b : Fin r) (x : Data r) :
    ExecWithin (B := .standard) w (ram[ if a < b then [ c ← a ] else [ c ← b ] ]) x
      (x.set c (min (x.regs a) (x.regs b))) 3 := by
  refine WP.execWithin ?_
  by_cases hlt : x.regs a < x.regs b
  · rw [min_eq_left hlt.le]; wram_exec [hlt]; rfl
  · rw [min_eq_right (not_lt.mp hlt)]; wram_exec [hlt]; rfl

/-- In-memory representation of a `CAState` (`flow`, `excess`, `height`, `cur`). -/
private structure CAMem (inst : Instance) (s : CAState inst.toNetwork) (mem : ℕ → ℕ) : Prop where
  hflow : ∀ u v : Fin inst.n,
    mem (4 + inst.n * inst.n + (u.val * inst.n + v.val)) = s.pr.flow u v
  hexcess : ∀ v : Fin inst.n, v ≠ inst.s →
    mem (4 + 2 * inst.n * inst.n + v.val) = (s.pr.flow.excess v).toNat
  hheight : ∀ v : Fin inst.n,
    mem (4 + 2 * inst.n * inst.n + inst.n + v.val) = s.pr.height v
  hcur : ∀ v : Fin inst.n, ∃ k ≤ inst.n,
    mem (4 + 2 * inst.n * inst.n + 2 * inst.n + v.val) = k ∧
    s.cur v = (List.finRange inst.n).drop k

private theorem CAMem.of_mem_eq {inst : Instance} {s : CAState inst.toNetwork} {m₁ m₂ : ℕ → ℕ}
    (h : CAMem inst s m₁)
    (hm : ∀ a, 4 + inst.n * inst.n ≤ a → a < 4 + 2 * inst.n * inst.n + 3 * inst.n → m₂ a = m₁ a) :
    CAMem inst s m₂ :=
  { hflow := fun u v => by
      have hlt := List.mul_add_lt_sq u.isLt v.isLt
      exact (hm _ (by omega) (by nlinarith)).trans (h.hflow u v)
    hexcess := fun v hv =>
      (hm _ (by nlinarith [v.isLt]) (by omega)).trans (h.hexcess v hv)
    hheight := fun v =>
      (hm _ (by nlinarith [v.isLt]) (by omega)).trans (h.hheight v)
    hcur := fun v => by
      obtain ⟨k, hk, hm1, hdrop⟩ := h.hcur v
      exact ⟨k, hk, (hm _ (by nlinarith [v.isLt]) (by omega)).trans hm1, hdrop⟩ }

private theorem caMem_unique {inst : Instance} {s₁ s₂ : CAState inst.toNetwork} {m : ℕ → ℕ}
    (h₁ : CAMem inst s₁ m) (h₂ : CAMem inst s₂ m) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨f₁, h₁'⟩, c₁⟩
  rcases s₂ with ⟨⟨f₂, h₂'⟩, c₂⟩
  congr 1
  · congr 1
    · exact Preflow.ext (funext fun u => funext fun v => (h₁.hflow u v).symm.trans (h₂.hflow u v))
    · exact funext fun v => (h₁.hheight v).symm.trans (h₂.hheight v)
  · exact funext fun v => by
      obtain ⟨k₁, _, hm₁, hd₁⟩ := h₁.hcur v
      obtain ⟨k₂, _, hm₂, hd₂⟩ := h₂.hcur v
      exact (hd₁.trans (congrArg (List.drop · _) (hm₁.symm.trans hm₂))).trans hd₂.symm

/-- In-memory representation of the active vertex list `done ++ todo` and cursor `rPos`. -/
private structure OrderMem (inst : Instance) (done todo : List (Fin inst.n)) (x : Data 32) :
    Prop where
  hrPos : x.regs rPos = done.length
  hlen : (done ++ todo).length = inst.n - 2
  hmem : ∀ (i : ℕ) (hi : i < (done ++ todo).length),
    x.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + i) = ((done ++ todo)[i]'hi).val

private theorem OrderMem.of_eq {inst : Instance} {done todo : List (Fin inst.n)} {x y : Data 32}
    (h : OrderMem inst done todo x) (hr : y.regs rPos = x.regs rPos)
    (hm : ∀ i < inst.n - 2,
      y.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + i) =
        x.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + i)) :
    OrderMem inst done todo y :=
  { hrPos := hr.trans h.hrPos
    hlen := h.hlen
    hmem := fun i hi => (hm i (h.hlen ▸ hi)).trans (h.hmem i hi) }

/-- Combined outer invariant at step boundaries of `outerCode`. -/
private structure RTFMem (inst : Instance) (st : RTFState inst.toNetwork) (x : Data 32) : Prop where
  hinv : RTFInv (defaultAdj inst.n) st
  hca : CAMem inst st.ca x.mem
  hord : OrderMem inst st.done st.todo x

private theorem rtfMem_unique {inst : Instance} {st₁ st₂ : RTFState inst.toNetwork} {x : Data 32}
    (h₁ : RTFMem inst st₁ x) (h₂ : RTFMem inst st₂ x) : st₁ = st₂ := by
  rcases st₁ with ⟨ca₁, done₁, todo₁⟩
  rcases st₂ with ⟨ca₂, done₂, todo₂⟩
  have hcat : done₁ ++ todo₁ = done₂ ++ todo₂ :=
    List.ext_getElem (h₁.hord.hlen.trans h₂.hord.hlen.symm) fun i hi₁ hi₂ =>
      Fin.ext ((h₁.hord.hmem i hi₁).symm.trans (h₂.hord.hmem i hi₂))
  obtain ⟨hd, ht⟩ := List.append_inj hcat (h₁.hord.hrPos.symm.trans h₂.hord.hrPos)
  simp only [RTFState.mk.injEq]
  exact ⟨caMem_unique h₁.hca h₂.hca, hd, ht⟩

end Invariants

/-! ### Initialization specifications -/

section Initialization

private theorem WP.of_fillConst {w b k val : ℕ} {m : ℕ → ℕ}
    {base len vreg one idx addr : Fin 32} {x : Data 32} {Q : Data 32 → ℕ → Prop}
    (hib : idx ≠ base) (hil : idx ≠ len) (hiv : idx ≠ vreg) (hio : idx ≠ one)
    (hab : addr ≠ base) (hal : addr ≠ len) (hav : addr ≠ vreg) (hao : addr ≠ one)
    (hai : addr ≠ idx) (hm : x.mem = m) (hb : x.regs base = b) (hk : x.regs len = k)
    (hv : x.regs vreg = val) (h1 : x.regs one = 1)
    (hfit_end : Fits w (b + k)) (hfit_len : Fits w k)
    (hQ : ∀ r, Q (x.havoc (fillConst base len vreg one idx addr) r (fill m b k val))
      (5 * k + 3)) :
    WP w (fillConst base len vreg one idx addr) x Q := by
  obtain ⟨y, hy, -, -, hmem⟩ := fillConst_exec hib hil hiv hio hab hal hav hao hai h1
    (hb ▸ hk ▸ hfit_end) (hk ▸ hfit_len)
  have he := hy.within.eq_havoc
  rw [hmem, hm, hb, hk, hv] at he
  exact WP.of_execWithin (hk ▸ hy.within) (he ▸ hQ y.regs)

private theorem setupCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 20 ∧ CtxInv inst y := by
  have hn := inst.n_pos
  have hm1 := inst.init_mem_n (r := 32)
  have hm2 := inst.init_mem_s (r := 32)
  have hm3 := inst.init_mem_t (r := 32)
  refine WP.exists_execWithin ?_
  wram_exec * [setupCode, Data.init_regs, hm1, hm2, hm3]
  · have hst : inst.s = inst.t := Fin.ext hc
    constructor <;> first | (intro _ _; rfl) | (wram_simp [hst]; ring) | wram_simp [hst]
  · have hst : inst.s ≠ inst.t := fun h => hc (congrArg Fin.val h)
    constructor <;> first | (intro _ _; rfl) | (wram_simp [hst]; ring) | wram_simp [hst]
  all_goals exact fits_of_addr hw (by have := Nat.sub_le inst.n 2; nlinarith)

private theorem zeroOutCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s = inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroOutCode x y (5 * inst.n * inst.n + 5 * inst.n + 15) ∧
      CtxInv inst y ∧ y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hn := inst.n_pos
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have hout_def : inst.out = ⟨[], Flow.zero inst.toNetwork, ∅⟩ := by
    unfold Instance.out relabelToFrontDense relabelToFront relabelToFrontWith
    rw [ite_eq_left (show inst.toNetwork.s = inst.toNetwork.t from hst)]
  have hval0 : inst.maxFlowValue = 0 := by
    simp [Instance.maxFlowValue, hout_def, Network.Flow.value, Network.Flow.netOut,
      Network.Flow.zero]
  set m₁ := Function.update (Function.update x.mem (4 + 2 * inst.n * inst.n + 4 * inst.n)
      (inst.n + inst.n * inst.n + 1)) (4 + 2 * inst.n * inst.n + 4 * inst.n + 1) 0
  refine WP.exists_execWithin ?_
  unfold zeroOutCode
  refine WP.seq (WP.seq ?_)
  wram_exec * [zeroOutPfx]
  · refine WP.of_fillConst (m := m₁) (b := 4 + 2 * inst.n * inst.n + 4 * inst.n + 2)
      (k := inst.n + inst.n * inst.n) (val := 0)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *)
      (fits_of_addr hw (by omega)) (fits_of_addr hw (by omega)) fun v => ?_
    wram_exec *
    have hno {a : ℕ} (ha : a < 4 + 2 * inst.n * inst.n + 4 * inst.n + 2) :
        fill m₁ (4 + 2 * inst.n * inst.n + 4 * inst.n + 2) (inst.n + inst.n * inst.n) 0 a =
          m₁ a :=
      fill_of_not_owns fun h => absurd h.1 (not_le.mpr ha)
    have hyes {k : ℕ} (hk : k < inst.n + inst.n * inst.n) :
        fill m₁ (4 + 2 * inst.n * inst.n + 4 * inst.n + 2) (inst.n + inst.n * inst.n) 0
          (4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + k) = 0 :=
      fill_of_owns (by simp only [Block.Owns]; omega)
    refine ⟨by nlinarith, by struct_frame hx, by wram_simp [hval0], ?_⟩
    · wram_simp *
      refine outputList_eq_answerWords inst _
        (by rw [hno (by omega)]; dsimp only [m₁]; rw [Function.update_of_ne (by omega),
          Function.update_self]; omega)
        (by rw [hno (by omega)]; dsimp only [m₁]; rw [Function.update_self, hval0])
        (fun v => (hyes (lt_add_of_lt_of_nonneg v.isLt (Nat.zero_le _))).trans
          (by simp [hout_def]))
        fun u v => ?_
      rw [Nat.add_assoc (4 + 2 * inst.n * inst.n + 4 * inst.n + 2),
        hyes (Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) _), hout_def]
      rfl
  all_goals exact fits_of_addr hw (by omega)

private theorem initNonTermCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w initNonTermCode x y (5 * inst.n * inst.n + 40 * inst.n + 18) ∧
      CtxInv inst y ∧
      RTFMem inst
        (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork)) y := by
  have hn := inst.n_pos
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have hs_lt := inst.s.isLt
  have ht_lt := inst.t.isLt
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  refine WP.exists_execWithin ?_
  unfold initNonTermCode
  refine WP.seq (WP.seq ?_)
  wram_exec * [initPrefix1]
  · refine WP.of_fillConst (m := x.mem) (b := 4 + inst.n * inst.n)
      (k := inst.n * inst.n + 3 * inst.n) (val := 0)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by wram_simp *) (by wram_simp *; ring) (by wram_simp *) (by wram_simp *)
      (fits_of_addr hw (by omega)) (fits_of_addr hw (by omega)) fun v₁ => ?_
    wram_exec * [initMid]
    · set m₀ := Function.update
        (fill x.mem (4 + inst.n * inst.n) (inst.n * inst.n + 3 * inst.n) 0)
        (4 + 2 * inst.n * inst.n + inst.n + inst.s.val) inst.n
      have hm₀_low : ∀ a < 4 + inst.n * inst.n, m₀ a = x.mem a := fun a ha => by
        dsimp only [m₀]
        rw [Function.update_of_ne (by omega),
          fill_of_not_owns fun h => absurd h.1 (not_le.mpr ha)]
      have hm₀_zero : ∀ a, 4 + inst.n * inst.n ≤ a → a < 4 + 2 * inst.n * inst.n + 3 * inst.n →
          a ≠ 4 + 2 * inst.n * inst.n + inst.n + inst.s.val → m₀ a = 0 := fun a h1 h2 hne => by
        dsimp only [m₀]
        rw [Function.update_of_ne hne, fill_of_owns (by simp only [Block.Owns]; omega)]
      let P1 (k : ℕ) (z : Data 32) : Prop :=
        (∀ a < 4 + inst.n * inst.n, z.mem a = x.mem a) ∧
        (∀ u v : Fin inst.n, z.mem (4 + inst.n * inst.n + (u.val * inst.n + v.val)) =
          if u = inst.s ∧ v.val < k then inst.cap u v else 0) ∧
        (∀ v : Fin inst.n, v ≠ inst.s → z.mem (4 + 2 * inst.n * inst.n + v.val) =
          if v.val < k then inst.cap inst.s v else 0) ∧
        (∀ v : Fin inst.n, z.mem (4 + 2 * inst.n * inst.n + inst.n + v.val) =
          Preflow.initialHeight inst.toNetwork v) ∧
        (∀ v : Fin inst.n, z.mem (4 + 2 * inst.n * inst.n + 2 * inst.n + v.val) = 0)
      refine WP.loop_count (N := inst.n) (T := 10) P1 (by decide) (by wram_simp *)
        (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
      · wram_simp [P1, Data.set_mem, Data.write_mem]
        refine ⟨hm₀_low,
          fun u v => by
            have := List.mul_add_lt_sq u.isLt v.isLt
            simpa using hm₀_zero _ (by omega) (by omega) (by omega),
          fun v _ => by
            have := v.isLt
            simpa using hm₀_zero _ (by omega) (by omega) (by omega),
          fun v => by
            have := v.isLt
            unfold Preflow.initialHeight
            simp only [Fintype.card_fin]
            by_cases hvs : v = inst.s
            · subst hvs; simp [Instance.toNetwork]
            · rw [ite_eq_right (show v ≠ inst.toNetwork.s from hvs)]
              exact hm₀_zero _ (by omega) (by omega) (fun h => hvs (Fin.ext (by omega))),
          fun v => by
            have := v.isLt
            exact hm₀_zero _ (by omega) (by omega) (by omega)⟩
      · intro k hk v₂ m₂ hidx ⟨hlow, hfl, hex, hht, hcu⟩
        wram_simp at hidx hlow hfl hex hht hcu
        let vk : Fin inst.n := ⟨k, hk⟩
        have hsnk : inst.s.val * inst.n + k < inst.n * inst.n :=
          List.mul_add_lt_sq inst.s.isLt vk.isLt
        have hcap_mem : m₂ (4 + (inst.s.val * inst.n + k)) = inst.cap inst.s vk :=
          (hlow _ (by omega)).trans (hx.cap_eq inst.s vk)
        have hcap_fit : Fits w (inst.cap inst.s vk) :=
          fits_val_of_le_two_maxCap hw (by have := inst.cap_le_maxCap inst.s vk; omega)
        have hflow_step : ∀ u v : Fin inst.n,
            Function.update m₂ (4 + inst.n * inst.n + (inst.s.val * inst.n + k))
              (inst.cap inst.s vk) (4 + inst.n * inst.n + (u.val * inst.n + v.val)) =
              if u = inst.s ∧ v.val < k + 1 then inst.cap u v else 0 := fun u v => by
          by_cases huv : u = inst.s ∧ v.val = k
          · obtain ⟨rfl, hvk⟩ := huv; simp [show v = vk from Fin.ext hvk, vk]
          · rw [Function.update_of_ne (fun h => huv <| by
              obtain ⟨hu, hv⟩ := List.fin_mul_add_inj.mp
                (by lia : u.val * inst.n + v.val = inst.s.val * inst.n + vk.val)
              exact ⟨hu, congrArg Fin.val hv⟩), hfl u v]
            by_cases hu : u = inst.s
            · simp [hu, le_iff_lt_or_eq, show v.val ≠ k from fun h => huv ⟨hu, h⟩]
            · simp [hu]
        wram_exec * [saturateBody, hidx, hcap_mem]
        · wram_simp [P1, Data.set_mem, Data.write_mem]
          refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hlow a ha,
            hflow_step,
            fun v hvs => by
              have := v.isLt
              rw [Function.update_of_ne (by omega)]
              simpa [le_iff_lt_or_eq,
                show v.val ≠ k from fun h => hvs (Fin.ext (h.trans hc))] using hex v hvs,
            fun v => by have := v.isLt; rw [Function.update_of_ne (by omega)]; exact hht v,
            fun v => by have := v.isLt; rw [Function.update_of_ne (by omega)]; exact hcu v⟩
        · wram_simp [P1, Data.set_mem, Data.write_mem]
          refine ⟨fun a ha => by
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hlow a ha,
            fun u v => by
              have := List.mul_add_lt_sq u.isLt v.isLt
              rw [Function.update_of_ne (by omega)]
              exact hflow_step u v,
            fun v hvs => by
              have := v.isLt
              by_cases hvk : v.val = k
              · simp [show v = vk from Fin.ext hvk, vk]
              · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                simpa [le_iff_lt_or_eq, hvk] using hex v hvs,
            fun v => by
              have := v.isLt
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hht v,
            fun v => by
              have := v.isLt
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hcu v⟩
        all_goals exact fits_of_addr hw (by omega)
      · intro v₂ m₂ _ ⟨hlow, hfl, hex, hht, hcu⟩
        wram_simp at hlow hfl hex hht hcu
        have hca : CAMem inst (CAState.init inst.toNetwork (defaultAdj inst.n)) m₂ :=
          { hflow := fun u v => by
              rw [hfl u v]
              by_cases hus : u = inst.s <;>
                simp [CAState.init, PushRelabel.init, Preflow.initial,
                  Instance.toNetwork, v.isLt, hus]
            hexcess := fun v hv => by
              rw [hex v hv, ite_eq_left v.isLt]
              simp only [CAState.init, PushRelabel.init]
              rw [initial_excess_eq inst v hv, Int.toNat_natCast]
            hheight := hht
            hcur := fun v => ⟨0, Nat.zero_le _, hcu v, by simp [CAState.init, defaultAdj]⟩ }
        wram_exec *
        let P2 (k : ℕ) (z : Data 32) : Prop :=
          (∀ a < 4 + 2 * inst.n * inst.n + 3 * inst.n, z.mem a = m₂ a) ∧
          let pfx := ((List.finRange inst.n).take k).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t)
          z.regs rPos = pfx.length ∧
          ∀ (i : ℕ) (hi : i < pfx.length),
            z.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + i) = (pfx[i]'hi).val
        refine WP.loop_count (N := inst.n) (T := 8) P2 (by decide) (by wram_simp *)
          (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
        · wram_simp [P2, Data.set_mem]; simp
        · intro k hk v₃ m₃ hidx ⟨hmlow, hpos, hmem_p⟩
          wram_simp at hidx hmlow hpos hmem_p
          let vk : Fin inst.n := ⟨k, hk⟩
          let pfx := ((List.finRange inst.n).take k).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t)
          have hpfx_le :
              (((List.finRange inst.n).take k).filter
                (fun v => v ≠ inst.s ∧ v ≠ inst.t)).length ≤ k :=
            (List.length_filter_le _ _).trans (by simp)
          have htake :
              ((List.finRange inst.n).take (k + 1)).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t) =
                if vk ≠ inst.s ∧ vk ≠ inst.t then pfx ++ [vk] else pfx := by
            rw [List.take_succ_finRange hk, List.filter_append]
            by_cases hnt : vk ≠ inst.s ∧ vk ≠ inst.t <;> simp [pfx, vk, hnt]
          have hskip (hnt : ¬(vk ≠ inst.s ∧ vk ≠ inst.t)) :
              (∀ a < 4 + 2 * inst.n * inst.n + 3 * inst.n, m₃ a = m₂ a) ∧
              let pfx' := ((List.finRange inst.n).take (k + 1)).filter
                (fun v => v ≠ inst.s ∧ v ≠ inst.t)
              v₃ rPos = pfx'.length ∧
              ∀ (i : ℕ) (hi : i < pfx'.length),
                m₃ (4 + 2 * inst.n * inst.n + 3 * inst.n + i) = (pfx'[i]'hi).val := by
            rw [ite_eq_right hnt] at htake
            refine ⟨hmlow, by rw [htake]; exact hpos, fun i hi => ?_⟩
            rw [List.getElem_of_eq htake hi]
            exact hmem_p i (by simpa only [htake] using hi)
          by_cases hks : k = inst.s.val
          · wram_exec * [buildOrderBody, hidx, hks]
            · wram_simp [P2, Data.set_mem]
              exact ⟨hks.symm, hskip (by simp [show vk = inst.s from Fin.ext hks])⟩
            · exact fits_of_addr hw (by omega)
          · by_cases hkt : k = inst.t.val
            · wram_exec * [buildOrderBody, hidx, hks, hkt]
              · wram_simp [P2, Data.set_mem]
                exact ⟨hkt.symm, hskip (by simp [show vk = inst.t from Fin.ext hkt])⟩
              · exact fits_of_addr hw (by omega)
            · have hnt : vk ≠ inst.s ∧ vk ≠ inst.t :=
                ⟨fun h => hks (congrArg Fin.val h), fun h => hkt (congrArg Fin.val h)⟩
              rw [ite_eq_left hnt] at htake
              wram_exec * [buildOrderBody, hidx, hpos, hks, hkt]
              · wram_simp [P2, Data.set_mem, Data.write_mem]
                refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hmlow a ha,
                  by rw [htake]; simp [pfx], fun i hi => ?_⟩
                have hi' : i < (pfx ++ [vk]).length := htake ▸ hi
                rw [List.getElem_of_eq htake hi]
                by_cases hil : i < pfx.length
                · dsimp only [pfx] at hil
                  rw [Function.update_of_ne (by omega), List.getElem_append_left hil]
                  exact hmem_p i hil
                · obtain rfl : i = pfx.length := by simp at hi'; omega
                  rw [Function.update_self, List.getElem_append_right le_rfl]
                  simp [vk]
              all_goals exact fits_of_addr hw (by omega)
        · intro v₃ m₃ _ ⟨hmlow, _, hmem_p⟩
          wram_simp at hmlow hmem_p
          wram_exec *
          have hinit_inv : RTFInv (defaultAdj inst.n)
              (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork)) :=
            rtfInv_init (N := inst.toNetwork) hst (nodup_nonTermFin inst.toNetwork)
              (mem_nonTermFin inst.toNetwork)
          have htake_n :
              ((List.finRange inst.n).take inst.n).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t) =
                nonTermFin inst.toNetwork := by
            rw [List.take_of_length_le (by simp)]; rfl
          refine ⟨by wram_simp *; nlinarith, by struct_frame hx, ?_⟩
          exact
            { hinv := hinit_inv
              hca := hca.of_mem_eq fun a _ ha2 => by wram_simp [Data.set_mem, hmlow a ha2]
              hord :=
                { hrPos := by wram_simp [RTFState.init]; rfl
                  hlen := rtfInv_length_eq hinit_inv hst
                  hmem := fun i hi => by
                    wram_simp [Data.set_mem]
                    have hi' : i < (nonTermFin inst.toNetwork).length := by
                      simpa [RTFState.init] using hi
                    exact (hmem_p i (htake_n ▸ hi')).trans
                      (congrArg Fin.val (List.getElem_of_eq htake_n (htake_n ▸ hi'))) } }
    all_goals exact fits_of_addr hw (by nlinarith)
  all_goals exact fits_of_addr hw (by omega)

end Initialization

/-! ### Inner `discharge` lowering -/

section DischargeLowering

private theorem relabelCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} {s : CAState inst.toNetwork} (hs : CAInv (defaultAdj inst.n) s)
    (hact : s.pr.flow.IsActive u) (hcu : s.cur u = [])
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) :
    ∃ y, ExecWithin w relabelCode x y (21 * inst.n + 11) ∧
      CAMem inst ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩ y.mem ∧
      y.regs rRel = 1 ∧ y.regs rCur = 0 ∧ y.regs rHU = (s.pr.apply (.relabel u)).height u ∧
      (∀ a, a ≠ 4 + 2 * inst.n * inst.n + inst.n + u.val →
        a ≠ 4 + 2 * inst.n * inst.n + 2 * inst.n + u.val → y.mem a = x.mem a) := by
  have hn := inst.n_pos
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  let h := s.pr.height
  let S := fun k : ℕ =>
    Finset.univ.filter fun v : Fin inst.n => v.val < k ∧ 0 < s.pr.flow.resCap u v
  let P (k : ℕ) (z : Data 32) : Prop :=
    z.mem = x.mem ∧
    (∀ _ : ¬(S k).Nonempty, z.regs rMinH = 2 * inst.n) ∧
    (∀ hne : (S k).Nonempty, z.regs rMinH = (S k).inf' hne h)
  refine WP.exists_execWithin ?_
  wram_exec * [relabelCode]
  refine WP.loop_count (N := inst.n) (T := 19) P (by decide) (by wram_simp *)
    (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
  · wram_simp [P, Data.set_mem]
    exact ⟨fun _ => trivial, fun hne => by obtain ⟨w, hw⟩ := hne; simp [S] at hw⟩
  · intro k hk v₁ m₁ hidx ⟨hmem, hm0, hm1⟩
    wram_simp at hidx hmem hm0 hm1
    subst hmem
    let v : Fin inst.n := ⟨k, hk⟩
    have hv_val : v.val = k := rfl
    have hcap_uv : x.mem (4 + (u.val * inst.n + k)) = inst.cap u v := hx.cap_eq u v
    have hfl_uv : x.mem (4 + inst.n * inst.n + (u.val * inst.n + k)) = s.pr.flow u v :=
      hxca.hflow u v
    have hfl_vu : x.mem (4 + inst.n * inst.n + (k * inst.n + u.val)) = s.pr.flow v u :=
      hxca.hflow v u
    have hht_v : x.mem (4 + 2 * inst.n * inst.n + inst.n + k) = h v := hxca.hheight v
    have hrc_eq : inst.cap u v - s.pr.flow u v + s.pr.flow v u = s.pr.flow.resCap u v := rfl
    have huv_sq : u.val * inst.n + k < inst.n * inst.n := List.mul_add_lt_sq u.isLt v.isLt
    have hvu_sq : k * inst.n + u.val < inst.n * inst.n := List.mul_add_lt_sq v.isLt u.isLt
    obtain ⟨hf_rem, hf_rc⟩ := fits_resCap hw s.pr.flow u v
    have hS_sub : S (k + 1) = if 0 < s.pr.flow.resCap u v then insert v (S k) else S k := by
      ext w'
      by_cases hwv : w' = v
      · subst hwv; split_ifs with hpos <;> simp [S, hv_val, hpos]
      · split_ifs <;>
          simp [S, hwv, Nat.le_iff_lt_or_eq, show w'.val ≠ k from fun h => hwv (Fin.ext h)]
    by_cases hrc : 0 < s.pr.flow.resCap u v
    · rw [ite_eq_left hrc] at hS_sub
      have hv_le : h v ≤ 2 * inst.n - 1 := (hs.prInv.height_le v).trans (by simp)
      have hne' : (S (k + 1)).Nonempty := hS_sub ▸ ⟨v, Finset.mem_insert_self _ _⟩
      have h_new (hS : (S k).Nonempty) :
          (S (k + 1)).inf' hne' h = min (h v) ((S k).inf' hS h) := by
        simp only [hS_sub]; rw [Finset.inf'_insert (H := hS), min_comm]
      wram_exec * [relabelBody, hidx, hcap_uv, hfl_uv, hfl_vu, hrc_eq,
        s.pr.flow.le_cap u v, hrc, hht_v]
      · wram_simp [P, Data.set_mem]
        refine ⟨fun hk' => absurd hne' hk', fun _ => ?_⟩
        by_cases hS : (S k).Nonempty
        · have hm := hm1 hS; rw [h_new hS, min_eq_left (by omega)]
        · have hS_eq : S (k + 1) = {v} := by
            rw [hS_sub, Finset.not_nonempty_iff_eq_empty.mp hS]; rfl
          simp only [hS_eq, Finset.inf'_singleton]
      · wram_simp [P, Data.set_mem]
        have hS : (S k).Nonempty := by_contra fun hS => by have := hm0 hS; omega
        have hm := hm1 hS
        exact ⟨fun hk' => absurd hne' hk', fun _ => by rw [h_new hS, min_eq_right (by omega), ← hm]⟩
      all_goals exact fits_of_addr hw (by omega)
    · rw [ite_eq_right hrc] at hS_sub
      have hrc0 : s.pr.flow.resCap u v = 0 := by omega
      wram_exec * [relabelBody, hidx, hcap_uv, hfl_uv, hfl_vu, hrc_eq,
        s.pr.flow.le_cap u v, hrc0]
      · wram_simp [P, Data.set_mem]
        exact ⟨fun hk' => hm0 (hS_sub ▸ hk'),
          fun hk' => by simp only [hS_sub] at hk' ⊢; exact hm1 hk'⟩
      all_goals exact fits_of_addr hw (by omega)
  · intro v₁ m₁ _ ⟨hmem, _, hm1⟩
    wram_simp at hmem hm1
    subst hmem
    have hSn : S inst.n = s.pr.flow.resNbrs u := by ext v; simp [S, Preflow.resNbrs]
    have hne : (s.pr.flow.resNbrs u).Nonempty := s.pr.flow.resNbrs_nonempty hact.2.2
    have hm_eq : v₁ rMinH = (s.pr.flow.resNbrs u).inf' hne h := by
      simpa only [hSn] using hm1 (hSn ▸ hne)
    obtain ⟨hs', _⟩ := discharge_relabel_step (adjValid_defaultAdj inst.toNetwork) hs hact hcu
    have hnew_ht :
        (s.pr.apply (.relabel u)).height u = (s.pr.flow.resNbrs u).inf' hne h + 1 := by
      change s.pr.flow.relabel s.pr.height u u = _
      rw [Preflow.relabel_self]; simp [Preflow.relabelHeight, hne, h]
    have hnew_le : (s.pr.flow.resNbrs u).inf' hne h + 1 ≤ 2 * inst.n - 1 :=
      hnew_ht ▸ (hs'.prInv.height_le u).trans (by simp)
    have hu_lt := u.isLt
    wram_exec * [relabelTail, hm_eq]
    · wram_simp [Data.set_mem, Data.write_mem, ← hnew_ht]
      set m' := Function.update (Function.update x.mem (4 + 2 * inst.n * inst.n + inst.n + u.val)
          ((s.pr.apply (.relabel u)).height u)) (4 + 2 * inst.n * inst.n + 2 * inst.n + u.val) 0
      have hmem_out : ∀ a, a ≠ 4 + 2 * inst.n * inst.n + inst.n + u.val →
          a ≠ 4 + 2 * inst.n * inst.n + 2 * inst.n + u.val → m' a = x.mem a := fun a ha1 ha2 => by
        dsimp only [m']; rw [Function.update_of_ne ha2, Function.update_of_ne ha1]
      refine ⟨?_, hmem_out⟩
      exact
        { hflow := fun a b => by
            have := List.mul_add_lt_sq a.isLt b.isLt
            rw [hmem_out _ (by omega) (by omega)]; exact hxca.hflow a b
          hexcess := fun v hv => by
            have := v.isLt
            rw [hmem_out _ (by omega) (by omega)]; exact hxca.hexcess v hv
          hheight := fun v => by
            have := v.isLt
            by_cases hvu : v = u
            · subst hvu; dsimp only [m']
              rw [Function.update_of_ne (by omega), Function.update_self]
            · rw [hmem_out _ (fun h => hvu (Fin.ext (by omega))) (by omega), hxca.hheight v]
              exact (Preflow.relabel_of_ne _ _ hvu).symm
          hcur := fun v => by
            have := v.isLt
            by_cases hvu : v = u
            · subst hvu; exact ⟨0, Nat.zero_le _, by dsimp only [m']; simp, by simp [defaultAdj]⟩
            · obtain ⟨j, hj, hjm, hdrop⟩ := hxca.hcur v
              exact ⟨j, hj, (hmem_out _ (by omega) (fun h => hvu (Fin.ext (by omega)))).trans hjm,
                by simpa [Function.update_of_ne hvu] using hdrop⟩ }
    all_goals exact fits_of_addr hw (by omega)

private theorem admissibleCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u v : Fin inst.n} {s : CAState inst.toNetwork} (hs : CAInv (defaultAdj inst.n) s)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = v.val)
    (hxhu : x.regs rHU = s.pr.height u) :
    ∃ y, ExecWithin w admissibleCode x y 19 ∧
      y.mem = x.mem ∧ y.regs rRc = s.pr.flow.resCap u v ∧
      y.regs rVal2 =
        if 0 < s.pr.flow.resCap u v ∧ s.pr.height u = s.pr.height v + 1 then 1 else 0 := by
  have hn := inst.n_pos
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have huv_sq := List.mul_add_lt_sq u.isLt v.isLt
  have hvu_sq := List.mul_add_lt_sq v.isLt u.isLt
  have hv_lt := v.isLt
  have hv_le : s.pr.height v ≤ 2 * inst.n - 1 := (hs.prInv.height_le v).trans (by simp)
  obtain ⟨hf_rem, hf_rc⟩ := fits_resCap hw s.pr.flow u v
  have hrc_eq : inst.cap u v - s.pr.flow u v + s.pr.flow v u = s.pr.flow.resCap u v := rfl
  refine WP.exists_execWithin ?_
  by_cases hrc : 0 < s.pr.flow.resCap u v
  · wram_exec * [admissibleCode, resCapCode, admissibleTail, hx.cap_eq u v,
      hxca.hflow u v, hxca.hflow v u, hxca.hheight v, s.pr.flow.le_cap u v, hrc_eq, hrc]
    · exact ⟨rfl, by wram_simp, by wram_simp [hrc, hc]⟩
    · exact ⟨rfl, by wram_simp, by wram_simp [hrc, hc]⟩
    all_goals exact fits_of_addr hw (by omega)
  · have hrc0 : s.pr.flow.resCap u v = 0 := by omega
    wram_exec * [admissibleCode, resCapCode, admissibleTail, hx.cap_eq u v,
      hxca.hflow u v, hxca.hflow v u, s.pr.flow.le_cap u v, hrc_eq, hrc0]
    · exact ⟨rfl, by wram_simp [hrc0], by simp [hrc]⟩
    all_goals exact fits_of_addr hw (by omega)

private theorem pushBody_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u v : Fin inst.n} {s : CAState inst.toNetwork} (_hs : CAInv (defaultAdj inst.n) s)
    (hact : s.pr.flow.IsActive u)
    (hadm : 0 < s.pr.flow.resCap u v ∧ s.pr.height u = s.pr.height v + 1)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = v.val)
    (hxex : x.regs rEx = (s.pr.flow.excess u).toNat)
    (hxrc : x.regs rRc = s.pr.flow.resCap u v) :
    ∃ y, ExecWithin w pushBody x y 28 ∧
      CAMem inst ⟨s.pr.apply (.push u v), s.cur⟩ y.mem ∧
      y.regs rEx = ((s.pr.apply (.push u v)).flow.excess u).toNat ∧
      (∀ a, a < 4 + inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + inst.n ≤ a →
        y.mem a = x.mem a) := by
  have hn := inst.n_pos
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have huv_sq := List.mul_add_lt_sq u.isLt v.isLt
  have hvu_sq := List.mul_add_lt_sq v.isLt u.isLt
  have huv : u ≠ v := (⟨hact, hadm.1, hadm.2⟩ : s.pr.flow.CanPush s.pr.height u v).ne
  let δ := s.pr.flow.pushAmount u v
  let rev := min δ (s.pr.flow v u)
  have hδ_le_ex : δ ≤ (s.pr.flow.excess u).toNat := min_le_left _ _
  have hrev_le_δ : rev ≤ δ := min_le_left _ _
  have hrev_le_fvu : rev ≤ s.pr.flow v u := min_le_right _ _
  have hnew_fuv : s.pr.flow u v + (δ - rev) = (s.pr.flow.push u v) u v := by
    change _ = Preflow.pushFun s.pr.flow u v δ u v; simp [Preflow.pushFun, rev]
  have hnew_fvu : s.pr.flow v u - rev = (s.pr.flow.push u v) v u := by
    change _ = Preflow.pushFun s.pr.flow u v δ v u
    simp [Preflow.pushFun, huv, huv.symm, rev]
  have hexu_new : (s.pr.flow.excess u).toNat - δ = ((s.pr.flow.push u v).excess u).toNat := by
    have := s.pr.flow.excess_nonneg hact.1
    have := s.pr.flow.excess_push_self huv; omega
  have hf_fvu_new : Fits w (s.pr.flow v u - rev) := fits_val_of_le_two_maxCap hw (by
    have := (s.pr.flow.le_cap v u).trans (inst.cap_le_maxCap v u); omega)
  have hf_rem : Fits w (δ - rev) := fits_val_of_le_two_maxCap hw (by
    have : δ ≤ s.pr.flow.resCap u v := min_le_right _ _
    have := resCap_le_two_maxCap inst s.pr.flow u v; omega)
  have hf_fuv_new : Fits w (s.pr.flow u v + (δ - rev)) := fits_val_of_le_two_maxCap hw (by
    have h1 := ((s.pr.flow.push u v).le_cap u v).trans (inst.cap_le_maxCap u v)
    rw [← hnew_fuv] at h1; omega)
  have hf_exu_new : Fits w ((s.pr.flow.excess u).toNat - δ) :=
    fits_val_of_le_n_maxCap hw
      (hexu_new.symm ▸ preflow_excess_le inst (s.pr.flow.push u v) u hact.1)
  have hfl_vu_mem : x.mem (4 + inst.n * inst.n + (v.val * inst.n + u.val)) = s.pr.flow v u :=
    hxca.hflow v u
  have hfl_uv_mem :
      Function.update x.mem (4 + inst.n * inst.n + (v.val * inst.n + u.val)) (s.pr.flow v u - rev)
        (4 + inst.n * inst.n + (u.val * inst.n + v.val)) = s.pr.flow u v := by
    rw [Function.update_of_ne (fun h =>
      huv (List.fin_mul_add_inj.mp (by omega : u.val * inst.n + v.val = v.val * inst.n + u.val)).1),
      hxca.hflow u v]
  set m₁ := Function.update (Function.update (Function.update x.mem
      (4 + inst.n * inst.n + (v.val * inst.n + u.val)) (s.pr.flow.push u v v u))
      (4 + inst.n * inst.n + (u.val * inst.n + v.val)) (s.pr.flow.push u v u v))
      (4 + 2 * inst.n * inst.n + u.val) ((s.pr.flow.push u v).excess u).toNat
  have hpost_push (mem : ℕ → ℕ)
      (hagree : ∀ a, (a < 4 + 2 * inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + inst.n ≤ a) →
        mem a = m₁ a)
      (hex : ∀ w : Fin inst.n, w ≠ inst.s →
        mem (4 + 2 * inst.n * inst.n + w.val) = ((s.pr.flow.push u v).excess w).toNat) :
      CAMem inst ⟨s.pr.apply (.push u v), s.cur⟩ mem ∧
        ∀ a, a < 4 + inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + inst.n ≤ a →
          mem a = x.mem a := by
    have hout : ∀ a, a < 4 + inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + inst.n ≤ a →
        mem a = x.mem a := fun a ha => by
      rw [hagree _ (ha.imp (by omega) id)]
      dsimp only [m₁]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    refine ⟨{ hflow := fun a b => by
                have := List.mul_add_lt_sq a.isLt b.isLt
                rw [hagree _ (Or.inl (by omega))]
                dsimp only [m₁]
                rw [Function.update_of_ne (by omega)]
                by_cases hab : a = u ∧ b = v
                · obtain ⟨rfl, rfl⟩ := hab; rw [Function.update_self]; rfl
                · rw [Function.update_of_ne fun h => hab (List.fin_mul_add_inj.mp (by omega))]
                  by_cases hba : a = v ∧ b = u
                  · obtain ⟨rfl, rfl⟩ := hba; rw [Function.update_self]; rfl
                  · rw [Function.update_of_ne fun h => hba (List.fin_mul_add_inj.mp (by omega)),
                      hxca.hflow a b]
                    change s.pr.flow a b = Preflow.pushFun s.pr.flow u v δ a b
                    simp [Preflow.pushFun, hab, hba]
              hexcess := hex
              hheight := fun w => (hout _ (Or.inr (by omega))).trans (hxca.hheight w)
              hcur := fun w => by
                obtain ⟨k, hk, hkm, hdrop⟩ := hxca.hcur w
                exact ⟨k, hk, (hout _ (Or.inr (by omega))).trans hkm, hdrop⟩ }, hout⟩
  have hex_m1_of_ne : ∀ w : Fin inst.n, w ≠ inst.s → w ≠ u → w ≠ v →
      m₁ (4 + 2 * inst.n * inst.n + w.val) = ((s.pr.flow.push u v).excess w).toNat :=
    fun w hw_ne hwu hwv => by
      dsimp only [m₁]
      rw [Function.update_of_ne (fun h => hwu (Fin.ext (by omega))),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hxca.hexcess w hw_ne]
      exact congrArg Int.toNat (s.pr.flow.excess_push_of_ne hwu hwv).symm
  refine WP.exists_execWithin ?_
  unfold pushBody pushPart1 pushDeltaCode
  refine WP.seq (WP.seq (WP.of_execWithin
    (by simpa [hxex, hxrc] using min_reg_exec (w := w) rDelta rEx rRc x) ?_))
  wram_exec * [pushMid1, hfl_vu_mem]
  · unfold pushRevCode
    refine WP.of_execWithin (by
      have h := min_reg_exec (w := w) rRev rDelta rVal
        (((((x.set rDelta δ).set rAddr2 (v.val * inst.n)).set rAddr2 (v.val * inst.n + u.val)).set
          rAddr2 (4 + inst.n * inst.n + (v.val * inst.n + u.val))).set rVal (s.pr.flow v u))
      wram_simp at h; exact h) ?_
    dsimp only [rev] at hrev_le_δ hrev_le_fvu hnew_fuv hnew_fvu
    dsimp only [rev] at hf_fvu_new hf_rem hf_fuv_new hfl_uv_mem
    have hfl_uv_push :
        Function.update x.mem (4 + inst.n * inst.n + (v.val * inst.n + u.val))
          ((s.pr.flow.push u v).toFun v u) (4 + inst.n * inst.n + (u.val * inst.n + v.val)) =
          s.pr.flow u v := by
      simpa [← hnew_fvu] using hfl_uv_mem
    by_cases hvs : v = inst.s
    · wram_exec * [pushMid2, pushTail, hfl_uv_push, hrev_le_fvu, hrev_le_δ, hδ_le_ex,
        hnew_fvu, hnew_fuv, hexu_new, (congrArg Fin.val hvs).symm]
      · obtain ⟨hca, hframe⟩ := hpost_push m₁ (fun _ _ => rfl) fun w hw_ne => by
          rcases eq_or_ne w u with rfl | hwu
          · dsimp only [m₁]; rw [Function.update_self]
          · exact hex_m1_of_ne w hw_ne hwu fun h => hw_ne (h.trans hvs)
        wram_simp [Data.set_mem, Data.write_mem]
        rw [hfl_uv_push, hnew_fuv]
        exact ⟨hca, rfl, hframe⟩
      all_goals
        first
        | (simp only [Data.set_mem, Data.write_mem]; rw [hfl_uv_push]; exact hf_fuv_new)
        | exact fits_of_addr hw (by omega)
    · have hexv_new : (s.pr.flow.excess v).toNat + δ = ((s.pr.flow.push u v).excess v).toNat := by
        have := s.pr.flow.excess_nonneg hvs
        have := s.pr.flow.excess_push_target huv; omega
      have hf_exv_new : Fits w ((s.pr.flow.excess v).toNat + δ) :=
        fits_val_of_le_n_maxCap hw
          (hexv_new.symm ▸ preflow_excess_le inst (s.pr.flow.push u v) v hvs)
      wram_exec * [pushMid2, pushTail, hfl_uv_push, hrev_le_fvu, hrev_le_δ, hδ_le_ex,
        hnew_fvu, hnew_fuv, hexu_new, show v.val ≠ inst.s.val from fun h => hvs (Fin.ext h),
        hxca.hexcess v hvs, hexv_new]
      · obtain ⟨hca, hframe⟩ := hpost_push
          (Function.update m₁ (4 + 2 * inst.n * inst.n + v.val)
            ((s.pr.flow.push u v).excess v).toNat)
          (fun a ha => Function.update_of_ne (by omega) _ _)
          fun w hw_ne => by
            by_cases hwv : w = v
            · subst hwv; rw [Function.update_self]
            · rw [Function.update_of_ne (fun h => hwv (Fin.ext (by omega)))]
              by_cases hwu : w = u
              · subst hwu; dsimp only [m₁]; rw [Function.update_self]
              · exact hex_m1_of_ne w hw_ne hwu hwv
        wram_simp [Data.set_mem, Data.write_mem]
        rw [hfl_uv_push, hnew_fuv]
        exact ⟨hca, rfl, hframe⟩
      all_goals
        first
        | (simp only [Data.set_mem, Data.write_mem]; rw [hfl_uv_push]; exact hf_fuv_new)
        | exact fits_of_addr hw (by omega)
  all_goals exact fits_of_addr hw (by omega)

private theorem advanceCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} {k : ℕ} (hk : k < inst.n) {s : CAState inst.toNetwork}
    (_hs : CAInv (defaultAdj inst.n) s) (hcu : s.cur u = (List.finRange inst.n).drop k)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s x.mem)
    (hxu : x.regs rU = u.val) (hxcur : x.regs rCur = k) :
    let vs := (List.finRange inst.n).drop (k + 1)
    let s' : CAState inst.toNetwork := ⟨s.pr, Function.update s.cur u vs⟩
    ∃ y, ExecWithin w advanceCode x y 3 ∧ CAMem inst s' y.mem ∧ y.regs rCur = k + 1 ∧
      (∀ a, a ≠ 4 + 2 * inst.n * inst.n + 2 * inst.n + u.val → y.mem a = x.mem a) := by
  have hn := inst.n_pos
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have hu_lt := u.isLt
  refine WP.exists_execWithin ?_
  wram_exec * [advanceCode]
  · refine ⟨?_, by wram_simp, fun a ha => Data.write_mem_of_ne ha _⟩
    exact
      { hflow := fun a b => (Data.write_mem_of_ne
          (by have := List.mul_add_lt_sq a.isLt b.isLt; omega) _).trans (hxca.hflow a b)
        hexcess := fun w hw => (Data.write_mem_of_ne (by have := w.isLt; omega) _).trans
          (hxca.hexcess w hw)
        hheight := fun w => (Data.write_mem_of_ne (by have := w.isLt; omega) _).trans
          (hxca.hheight w)
        hcur := fun w => by
          by_cases hwu : w = u
          · subst hwu; exact ⟨k + 1, hk, Data.write_mem_self _ _ _, by simp⟩
          · obtain ⟨j, hj, hjm, hdrop⟩ := hxca.hcur w
            exact ⟨j, hj, (Data.write_mem_of_ne (fun h => hwu (Fin.ext (by omega))) _).trans hjm,
              by simpa [Function.update_of_ne hwu] using hdrop⟩ }
  all_goals exact fits_of_addr hw (by omega)

open scoped Classical in
private noncomputable def dischargePot (inst : Instance) (u : Fin inst.n) (y : Data 32) : ℕ :=
  if h : ∃ s : CAState inst.toNetwork, CAInv (defaultAdj inst.n) s ∧ CAMem inst s y.mem then
    let s := Classical.choose h
    let d := discharge (defaultAdj inst.n) id u s
    56 * d.ops.length +
      32 * (curPotential (defaultAdj inst.n) s - curPotential (defaultAdj inst.n) d.ca) +
      (25 * inst.n + 30) * s.pr.numRelabels d.ops
  else 0

private theorem dischargePot_eq (inst : Instance) (u : Fin inst.n) {s : CAState inst.toNetwork}
    (hs : CAInv (defaultAdj inst.n) s) {y : Data 32} (hca : CAMem inst s y.mem) :
    let d := discharge (defaultAdj inst.n) id u s
    dischargePot inst u y =
      56 * d.ops.length +
        32 * (curPotential (defaultAdj inst.n) s - curPotential (defaultAdj inst.n) d.ca) +
        (25 * inst.n + 30) * s.pr.numRelabels d.ops := by
  have h : ∃ s' : CAState inst.toNetwork, CAInv (defaultAdj inst.n) s' ∧ CAMem inst s' y.mem :=
    ⟨s, hs, hca⟩
  simp only [dischargePot, dite_eq_left h, caMem_unique (Classical.choose_spec h).2 hca]

private theorem dischargeCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    {u : Fin inst.n} (hus : u ≠ inst.s) (hut : u ≠ inst.t)
    {s₀ : CAState inst.toNetwork} (hs₀ : CAInv (defaultAdj inst.n) s₀)
    {x : Data 32} (hx : CtxInv inst x) (hxca : CAMem inst s₀ x.mem)
    (hxu : x.regs rU = u.val) :
    let d₀ := discharge (defaultAdj inst.n) id u s₀
    ∃ y, ExecWithin w dischargeCode x y
        (56 * d₀.ops.length +
          32 * (curPotential (defaultAdj inst.n) s₀ - curPotential (defaultAdj inst.n) d₀.ca) +
          (25 * inst.n + 30) * s₀.pr.numRelabels d₀.ops + 9) ∧
      CAMem inst d₀.ca y.mem ∧
      y.regs rRel = (if d₀.relabeled then 1 else 0) ∧
      (∀ a, a < 4 + inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + 3 * inst.n ≤ a →
        y.mem a = x.mem a) := by
  intro d₀
  have hadj := adjValid_defaultAdj inst.toNetwork
  have hn := inst.n_pos
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have hu_lt := u.isLt
  obtain ⟨k₀, hk₀, hkm₀, hdrop₀⟩ := hxca.hcur u
  let I' (y : Data 32) : Prop :=
    (∀ a, a < 4 + inst.n * inst.n ∨ 4 + 2 * inst.n * inst.n + 3 * inst.n ≤ a → y.mem a = x.mem a) ∧
    ∃ (s : CAState inst.toNetwork) (k : ℕ) (bRel : Bool),
      CAInv (defaultAdj inst.n) s ∧ CAMem inst s y.mem ∧
      y.regs rEx = (s.pr.flow.excess u).toNat ∧
      y.regs rHU = s.pr.height u ∧
      k ≤ inst.n ∧ y.regs rCur = k ∧ s.cur u = (List.finRange inst.n).drop k ∧
      y.regs rRel = (if bRel then 1 else 0) ∧
      (discharge (defaultAdj inst.n) id u s).ca = d₀.ca ∧
      (bRel || (discharge (defaultAdj inst.n) id u s).relabeled) = d₀.relabeled
  refine WP.exists_execWithin ?_
  wram_exec * [dischargeCode, dischargeInit, hxca.hexcess u hus, hxca.hheight u, hkm₀]
  · refine WP.loop_potential I' (dischargePot inst u) ?_ ?_ ?_
    · wram_simp [I', Data.set_mem]
      exact ⟨fun _ _ => trivial, s₀, k₀, false, hs₀, hxca, rfl, rfl, hk₀, rfl, hdrop₀, rfl, rfl,
        by simp [d₀]⟩
    · intro v m
        ⟨hytop, s, k, bRel, hs, hyca, hyex, hyhu, hk_le, hycur, hdrop, hyrel, hdca, hrel_eq⟩ hc
      have hpot_y := dischargePot_eq inst u hs hyca
      wram_simp [Cond.holds_lt, hx.hzero] at hytop hyca hyex hyhu hycur hyrel hc
      have hact : s.pr.flow.IsActive u := ⟨hus, hut, by omega⟩
      change WP w (Code.branch (.eq rCur rn) relabelCode dischargeElse) _ _
      by_cases hkn : k = inst.n
      · have hcur_nil : s.cur u = [] := by rw [hdrop, hkn, drop_finRange_eq_nil]
        refine WP.branch (fun _ => ?_)
          (fun h => absurd (by wram_simp [Cond.holds_eq, hycur, hkn, hx.hrn]) h)
        refine WP.of_spec_havoc (relabelCode_spec inst hw hs hact hcur_nil ?_ ?_ ?_) ?_
        · struct_frame hx
        · rw [Data.havoc_mem]; exact hyca
        · wram_simp [hxu]
        rintro v₁ m₁ ⟨hzca, hzrel, hzcur, hzhu, hzmem⟩
        wram_simp at hzca hzrel hzcur hzhu hzmem
        obtain ⟨hs', hd_eq⟩ := discharge_relabel_step hadj hs hact hcur_nil
        set s' : CAState inst.toNetwork :=
          ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩
        have hnr : s.pr.numRelabels (discharge (defaultAdj inst.n) id u s).ops =
            1 + (s.pr.apply (.relabel u)).numRelabels
              (discharge (defaultAdj inst.n) id u s').ops := by
          rw [hd_eq, State.numRelabels_cons]; rfl
        have hpot_step : curPotential (defaultAdj inst.n) s' ≤ curPotential (defaultAdj inst.n) s :=
          curPotential_relabel_step hadj hs hact hcur_nil
        refine ⟨?_, ?_⟩
        · wram_simp [I']
          exact ⟨fun a ha => (hzmem a (by omega) (by omega)).trans (hytop a ha),
            s', 0, true, hs', hzca, hyex, hzhu, Nat.zero_le _, hzcur,
            by simp [s', defaultAdj], hzrel,
            (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
            by simpa [congrArg DischargeOutput.relabeled hd_eq] using hrel_eq⟩
        · rw [hpot_y, dischargePot_eq inst u hs' (by rw [Data.havoc_mem]; exact hzca), hnr, hd_eq]
          dsimp only [s'] at hpot_step ⊢
          simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
          have hsub := Nat.sub_le_sub_right hpot_step
            (curPotential (defaultAdj inst.n)
              (discharge (defaultAdj inst.n) id u
                ⟨s.pr.apply (.relabel u), Function.update s.cur u (defaultAdj inst.n u)⟩).ca)
          omega
      · have hk_lt : k < inst.n := by omega
        let wv : Fin inst.n := ⟨k, hk_lt⟩
        have hcur_cons : s.cur u = wv :: (List.finRange inst.n).drop (k + 1) :=
          hdrop ▸ drop_finRange_eq_cons hk_lt
        refine WP.branch (fun h => absurd h (by wram_simp [Cond.holds_eq, hycur, hx.hrn]; omega))
          (fun _ => ?_)
        change WP w (admissibleCode.seq (Code.branch (.eq rVal2 one) pushBody advanceCode)) _ _
        refine WP.seq ?_
        refine WP.of_spec_havoc (admissibleCode_spec inst hw hs (u := u) (v := wv)
          ?_ ?_ ?_ ?_ ?_) ?_
        · struct_frame hx
        · rw [Data.havoc_mem]; exact hyca
        · wram_simp [hxu]
        · wram_simp [hycur]; rfl
        · wram_simp [hyhu]
        rintro v₁ m₁ ⟨hmem₁, hrc₁, hv2₁⟩
        wram_simp at hmem₁ hrc₁ hv2₁
        subst hmem₁
        by_cases hadm : 0 < s.pr.flow.resCap u wv ∧ s.pr.height u = s.pr.height wv + 1
        · refine WP.branch (fun _ => ?_)
            (fun h => absurd (by wram_simp [Cond.holds_eq, hv2₁, hadm, hx.hone]) h)
          refine WP.of_spec_havoc (pushBody_spec inst hw hs hact hadm ?_ ?_ ?_ ?_ ?_ ?_) ?_
          · struct_frame hx
          · rw [Data.havoc_mem]; exact hyca
          · wram_simp [hxu]
          · wram_simp [hycur]; rfl
          · wram_simp [hyex]
          · wram_simp [hrc₁]
          rintro v₂ m₂ ⟨hzca, hzex, hztop⟩
          wram_simp at hzca hzex hztop
          obtain ⟨hs', hd_eq⟩ := discharge_push_step hadj hs hact hcur_cons hadm
          set s' : CAState inst.toNetwork := ⟨s.pr.apply (.push u wv), s.cur⟩
          have hnr : s.pr.numRelabels (discharge (defaultAdj inst.n) id u s).ops =
              (s.pr.apply (.push u wv)).numRelabels
                (discharge (defaultAdj inst.n) id u s').ops := by
            rw [hd_eq, State.numRelabels_cons]; dsimp only [s']; simp [Op.IsRelabel]
          have hpot_step := curPotential_push_step (defaultAdj inst.n) s u wv
          refine ⟨?_, ?_⟩
          · wram_simp [I']
            exact ⟨fun a ha => (hztop a (ha.imp id (by omega))).trans (hytop a ha),
              s', k, bRel, hs', hzca, hzex, hyhu, hk_le, hycur, hdrop,
              hyrel, (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
              by rw [← congrArg DischargeOutput.relabeled hd_eq, hrel_eq]⟩
          · rw [hpot_y, dischargePot_eq inst u hs' (by rw [Data.havoc_mem]; exact hzca), hnr, hd_eq]
            dsimp only [s']; rw [hpot_step]; simp only [List.length_cons]; omega
        · refine WP.branch
            (fun h => absurd h (by wram_simp [Cond.holds_eq, hv2₁, hadm, hx.hone])) (fun _ => ?_)
          refine WP.of_spec_havoc (advanceCode_spec inst hw hk_lt hs hdrop ?_ ?_ ?_ ?_) ?_
          · struct_frame hx
          · rw [Data.havoc_mem]; exact hyca
          · wram_simp [hxu]
          · wram_simp [hycur]
          rintro v₂ m₂ ⟨hzca, hzcur, hzmem⟩
          wram_simp at hzca hzcur hzmem
          obtain ⟨hs', hd_eq⟩ := discharge_advance_step hadj hs hact hcur_cons hadm
          set s' : CAState inst.toNetwork :=
            ⟨s.pr, Function.update s.cur u ((List.finRange inst.n).drop (k + 1))⟩
          have hpot_step : curPotential (defaultAdj inst.n) s' + 1 =
              curPotential (defaultAdj inst.n) s :=
            curPotential_advance_step (defaultAdj inst.n) hus hut hcur_cons
          have hpot_d' := (discharge_spec hadj (norm := id) (fun _ => rfl) u hs').curPotential_le
          refine ⟨?_, ?_⟩
          · wram_simp [I']
            exact ⟨fun a ha => (hzmem a (by omega)).trans (hytop a ha),
              s', k + 1, bRel, hs', hzca, hyex, hyhu, hk_lt, hzcur,
              by simp [s'], hyrel, (congrArg DischargeOutput.ca hd_eq).symm.trans hdca,
              by rw [← congrArg DischargeOutput.relabeled hd_eq, hrel_eq]⟩
          · rw [hpot_y, dischargePot_eq inst u hs' (by rw [Data.havoc_mem]; exact hzca), hd_eq]
            dsimp only [s'] at hpot_step hpot_d' ⊢; omega
    · intro v m ⟨hytop, s_end, _, bRel, _, hyca, hyex, _, _, _, _, hyrel, hca_eq, hrel⟩ hstop
      wram_simp [Cond.holds_lt, hx.hzero] at hytop hyca hyex hyrel hstop
      have hnot_act : ¬s_end.pr.flow.IsActive u := fun ha => by have := ha.2.2; omega
      have hd_end := discharge_eq_of_not_isActive (adj := defaultAdj inst.n) id hnot_act
      have hs_end_eq : s_end = d₀.ca := by rw [← hca_eq, hd_end]
      have hbRel_eq : bRel = d₀.relabeled := by simpa [hd_end] using hrel
      have hpot_x₁ := dischargePot_eq inst u hs₀
        (y := ((((((x.set rRel 0).set rAddr (4 + 2 * inst.n * inst.n + u.val)).set rEx
          (s₀.pr.flow.excess u).toNat).set rAddr (4 + 2 * inst.n * inst.n + inst.n + u.val)).set
          rHU (s₀.pr.height u)).set rAddr (4 + 2 * inst.n * inst.n + 2 * inst.n + u.val)).set
          rCur k₀) hxca
      wram_simp [Data.havoc_mem]
      exact ⟨by rw [hpot_x₁], hs_end_eq ▸ hyca, by rw [hyrel, hbRel_eq], hytop⟩
  all_goals exact fits_of_addr hw (by omega)

end DischargeLowering

/-! ### Outer relabel-to-front loop lowering -/

section OuterLowering

private theorem shiftOrderCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (_hst : inst.s ≠ inst.t) {u : Fin inst.n} {done rest : List (Fin inst.n)}
    (hlen : (done ++ u :: rest).length = inst.n - 2)
    {x : Data 32} (hx : CtxInv inst x)
    (hxord : OrderMem inst done (u :: rest) x) (hxu : x.regs rU = u.val) :
    ∃ y, ExecWithin w shiftOrderCode x y (8 * inst.n + 6) ∧
      OrderMem inst [u] (done ++ rest) y ∧
      (∀ a, a < 4 + 2 * inst.n * inst.n + 3 * inst.n → y.mem a = x.mem a) := by
  have hn := inst.n_pos
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have hn2 : inst.n - 2 ≤ inst.n := Nat.sub_le inst.n 2
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have hpos_lt : done.length < inst.n - 2 := by
    rw [← hlen, List.length_append, List.length_cons]; omega
  let ord := done ++ u :: rest
  let ord' := [u] ++ (done ++ rest)
  have hord'_len : ord'.length = inst.n - 2 := by
    simp only [ord', List.singleton_append, List.length_cons, List.length_append]
    rw [List.length_append, List.length_cons] at hlen; omega
  let P (y : Data 32) : Prop :=
    y.regs rIdx ≤ done.length ∧
    (∀ a, a < 4 + 2 * inst.n * inst.n + 3 * inst.n → y.mem a = x.mem a) ∧
    (∀ (j : ℕ) (hj : j < done.length), j < y.regs rIdx →
      y.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + j) = (done[j]'hj).val) ∧
    (∀ (j : ℕ) (hj : j < done.length), y.regs rIdx ≤ j →
      y.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + (j + 1)) = (done[j]'hj).val) ∧
    (∀ (j : ℕ) (hj : j < inst.n - 2), done.length < j →
      y.mem (4 + 2 * inst.n * inst.n + 3 * inst.n + j) = (ord[j]'(hlen ▸ hj)).val)
  refine WP.exists_execWithin ?_
  wram_exec * [shiftOrderCode, hxord.hrPos]
  refine WP.loop_invariant (T := 6) P (fun y => y.regs rIdx) ?_ ?_ ?_
  · wram_simp [P, Data.set_mem]
    refine ⟨le_rfl, fun _ _ => trivial,
      fun j hj _ => by
        have hm := hxord.hmem j (by simp only [List.length_append]; omega)
        simpa [List.getElem_append_left hj] using hm,
      fun _ hj h => by omega,
      fun j hj _ => hxord.hmem j (hlen ▸ hj)⟩
  · intro v m ⟨hyidx, hylow, hypref, hysuf, hyrest⟩ hc
    wram_simp [Cond.holds_lt, hx.hzero] at hyidx hylow hypref hysuf hyrest hc
    set k := v rIdx
    have hk_dl : k - 1 < done.length := by omega
    have hread : m (4 + 2 * inst.n * inst.n + 3 * inst.n + (k - 1)) = (done[k - 1]'hk_dl).val :=
      hypref (k - 1) hk_dl (by omega)
    wram_exec * [shiftOrderBody, hread]
    · wram_simp [P, Data.set_mem, Data.write_mem]
      refine ⟨⟨by omega, fun a ha => by rw [Function.update_of_ne (by omega)]; exact hylow a ha,
        fun j hj hjk => by
          rw [Function.update_of_ne (by omega)]; exact hypref j hj (by omega),
        fun j hj hjk => by
          by_cases heq : j = k - 1
          · subst heq; rw [show (k - 1) + 1 = k by omega, Function.update_self]; exact hread
          · rw [Function.update_of_ne (by omega)]; exact hysuf j hj (by omega),
        fun j hj hjk => by rw [Function.update_of_ne (by omega)]; exact hyrest j hj hjk⟩,
        by omega⟩
    all_goals exact fits_of_addr hw (by omega)
  · intro v m ⟨_, hylow, _, hysuf, hyrest⟩ hstop
    wram_simp [Cond.holds_lt, hx.hzero] at hylow hysuf hyrest hstop
    have hk0 : v rIdx = 0 := by omega
    wram_exec * [shiftOrderTail]
    · wram_simp [Data.set_mem, Data.write_mem]
      refine ⟨
        { hrPos := by simp
          hlen := hord'_len
          hmem := fun i hi => by
            simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · simp
            · rw [Function.update_of_ne (by omega)]
              have hi1 : i = (i - 1) + 1 := by omega
              simp only [List.singleton_append]
              rw [getElem_congr_idx hi1, List.getElem_cons_succ]
              by_cases hid : i - 1 < done.length
              · simpa [show i - 1 + 1 = i by omega, List.getElem_append_left hid] using
                  hysuf (i - 1) hid (by omega)
              · have heq := hyrest i (hord'_len ▸ hi) (by omega)
                simp only [ord] at heq
                rw [heq, List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  getElem_congr_idx (show i - done.length = (i - 1 - done.length) + 1 by omega),
                  List.getElem_cons_succ] },
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact hylow a ha⟩

open scoped Classical in
private noncomputable def outerPot (inst : Instance) (y : Data 32) : ℕ :=
  if h : ∃ st : RTFState inst.toNetwork, RTFMem inst st y then
    let st := Classical.choose h
    let r := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st
    56 * r.1.length + 32 * curPotential (defaultAdj inst.n) st.ca +
      22 * rtfMeasure (Fin inst.n) st + (33 * inst.n + 38) * st.ca.pr.numRelabels r.1
  else 0

private theorem outerPot_eq (inst : Instance) {st : RTFState inst.toNetwork} {y : Data 32}
    (hmem : RTFMem inst st y) :
    let r := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st
    outerPot inst y =
      56 * r.1.length + 32 * curPotential (defaultAdj inst.n) st.ca +
        22 * rtfMeasure (Fin inst.n) st + (33 * inst.n + 38) * st.ca.pr.numRelabels r.1 := by
  have h : ∃ st' : RTFState inst.toNetwork, RTFMem inst st' y := ⟨st, hmem⟩
  simp only [outerPot, dite_eq_left h, rtfMem_unique (Classical.choose_spec h) hmem]

private theorem outerCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x)
    (hxrtf : RTFMem inst
      (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork)) x) :
    ∃ y, ExecWithin w outerCode x y (590 * inst.n ^ 3 + 76 * inst.n ^ 2 + 2) ∧
      CAInv (defaultAdj inst.n) (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
        (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork))).2.ca ∧
      (∀ v : Fin inst.n, ¬ (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
        (RTFState.init inst.toNetwork (defaultAdj inst.n)
          (nonTermFin inst.toNetwork))).2.ca.pr.flow.IsActive v) ∧
      CAMem inst (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
        (RTFState.init inst.toNetwork (defaultAdj inst.n)
          (nonTermFin inst.toNetwork))).2.ca y.mem ∧
      (∀ a < 4 + inst.n * inst.n, y.mem a = x.mem a) := by
  have hadj := adjValid_defaultAdj inst.toNetwork
  have hn := inst.n_pos
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  set st₀ := RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork)
  set r₀ := rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st₀
  let I (y : Data 32) : Prop :=
    (∀ a < 4 + inst.n * inst.n, y.mem a = x.mem a) ∧
    ∃ st : RTFState inst.toNetwork,
      RTFMem inst st y ∧
      (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st).2.ca = r₀.2.ca
  refine WP.exists_execWithin ?_
  unfold outerCode
  refine WP.loop_potential I (outerPot inst) ⟨fun _ _ => rfl, st₀, hxrtf, rfl⟩ ?_ ?_
  · intro v m ⟨hylow, st, hst_mem, hr_eq⟩ hc
    have hpot_y := outerPot_eq inst hst_mem
    wram_simp [Cond.holds_lt, hx.hrLim, ite_eq_right hst] at hylow hc
    have hpos_eq : v rPos = st.done.length := by
      have := hst_mem.hord.hrPos; wram_simp at this; exact this
    have htodo_ne : st.todo ≠ [] := by
      intro hnil; have hlen := hst_mem.hord.hlen
      rw [hnil, List.append_nil, ← hst_mem.hord.hrPos] at hlen; wram_simp at hlen; omega
    obtain ⟨u, rest, htodo⟩ := List.exists_cons_of_ne_nil htodo_ne
    have hu_mem : u ∈ st.done ++ u :: rest := List.mem_append_right _ List.mem_cons_self
    have hu_ne := (htodo ▸ hst_mem.hinv.mem_iff u).mp hu_mem
    have hdon_le : st.done.length ≤ inst.n := by
      have hlen := hst_mem.hord.hlen
      rw [htodo, List.length_append, List.length_cons] at hlen; omega
    have hu_addr : m (4 + 2 * inst.n * inst.n + 3 * inst.n + st.done.length) = u.val := by
      have hi : st.done.length < (st.done ++ st.todo).length := by
        rw [htodo, List.length_append, List.length_cons]; omega
      have hm := hst_mem.hord.hmem st.done.length hi
      wram_simp at hm; simpa [htodo] using hm
    wram_exec * [outerBody, hpos_eq, hu_addr]
    · wram_call (dischargeCode_spec inst hw hu_ne.1 hu_ne.2 hst_mem.hinv.caInv
        (by struct_frame hx) hst_mem.hca
        (by wram_simp)) framed with v₁ m₁ ⟨hdca, hdrel, hdtop⟩
      set d := discharge (defaultAdj inst.n) id u st.ca
      have hy₂_ord : OrderMem inst st.done (u :: rest)
          (Data.havoc dischargeCode
            (((Data.havoc outerBody x v m).set rAddr
              (4 + 2 * inst.n * inst.n + 3 * inst.n + st.done.length)).set rU u.val) v₁ m₁) :=
        (htodo ▸ hst_mem.hord).of_eq (by wram_simp [hpos_eq]) fun i hi => by
          wram_simp; exact hdtop _ (Or.inr (by omega))
      obtain ⟨hinv', hmeas', hr1, hr2⟩ := rtfLoop_step hadj hst_mem.hinv htodo hst
      set st' : RTFState inst.toNetwork :=
        if d.relabeled then { ca := d.ca, done := [u], todo := st.done ++ rest }
        else { ca := d.ca, done := st.done ++ [u], todo := rest }
      have hrca : (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st).2.ca =
          (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st').2.ca :=
        congrArg RTFState.ca hr2
      have hd := discharge_spec hadj (norm := id) (fun _ => rfl) u hst_mem.hinv.caInv
      have hst'_ca : st'.ca = d.ca := by dsimp only [st']; split_ifs <;> rfl
      have hpot_d : curPotential (defaultAdj inst.n) st'.ca ≤
          curPotential (defaultAdj inst.n) st.ca :=
        hst'_ca ▸ hd.curPotential_le
      have hpot_z_step : ∀ (z : Data 32) (T_br : ℕ), RTFMem inst st' z →
          T_br ≤ (if d.relabeled then 8 * inst.n + 7 else 3) →
          outerPot inst z +
            (2 + (2 + 56 * d.ops.length +
              32 * (curPotential (defaultAdj inst.n) st.ca -
                curPotential (defaultAdj inst.n) d.ca) +
              (25 * inst.n + 30) * st.ca.pr.numRelabels d.ops + 9 + T_br)) ≤
            outerPot inst (Data.havoc outerBody x v m) := by
        intro z T_br hz_mem hTbr
        rw [hpot_y, outerPot_eq inst hz_mem, ← hst'_ca]
        have hnr1 :
            st.ca.pr.numRelabels
                (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st).1 =
              st.ca.pr.numRelabels d.ops +
                st'.ca.pr.numRelabels
                  (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n)) st').1 := by
          rw [hr1, State.numRelabels_append, ← hd.pr_eq_run, hst'_ca]
        have hbr_rel : T_br ≤ 3 + (8 * inst.n + 7) * st.ca.pr.numRelabels d.ops := by
          by_cases hrel : d.relabeled = true
          · have h1 : T_br ≤ 8 * inst.n + 7 := by simpa [hrel] using hTbr
            have hmul := Nat.le_mul_of_pos_right (8 * inst.n + 7)
              (show 0 < st.ca.pr.numRelabels d.ops from hd.relabeled_iff.mp hrel)
            omega
          · have h2 : T_br ≤ 3 := by simpa [hrel] using hTbr
            omega
        exact outerPot_step_le inst.n _ _ _ _ _ _ _ _ _ _ _
          (by rw [hr1, List.length_append]) hpot_d hmeas' hnr1 hbr_rel
      unfold outerBranch
      by_cases hrel : d.relabeled = true
      · refine WP.branch (fun _ => ?_)
          (fun h => absurd (by wram_simp [Cond.holds_eq, hdrel, hrel, hx.hone]) h)
        refine WP.of_spec_havoc (shiftOrderCode_spec inst hw hst (htodo ▸ hst_mem.hord.hlen)
          ?_ hy₂_ord ?_) ?_
        · struct_frame hx
        · wram_simp
        rintro v₂ m₂ ⟨hzord, hzlow⟩
        wram_simp at hzlow
        have hz_mem : RTFMem inst st'
            (Data.havoc shiftOrderCode
              (Data.havoc dischargeCode
                (((Data.havoc outerBody x v m).set rAddr
                  (4 + 2 * inst.n * inst.n + 3 * inst.n + st.done.length)).set rU u.val) v₁ m₁)
              v₂ m₂) :=
          { hinv := hinv'
            hca := by
              rw [show st'.ca = d.ca by simp [st', hrel], Data.havoc_mem]
              exact hdca.of_mem_eq fun a _ ha2 => hzlow a ha2
            hord := by
              rw [show st'.done = [u] by simp [st', hrel],
                show st'.todo = st.done ++ rest by simp [st', hrel]]
              exact hzord }
        have hbound := hpot_z_step _ (8 * inst.n + 7) hz_mem (by simp [hrel])
        exact ⟨⟨fun a ha => by
            rw [Data.havoc_mem]
            exact ((hzlow a (by omega)).trans (hdtop a (Or.inl ha))).trans (hylow a ha),
          st', hz_mem, hrca.symm.trans hr_eq⟩, by omega⟩
      · have hrel_f : d.relabeled = false := Bool.eq_false_iff.mpr hrel
        refine WP.branch
          (fun h => absurd h (by wram_simp [Cond.holds_eq, hdrel, hrel_f, hx.hone]; decide))
          (fun _ => ?_)
        wram_exec * [hpos_eq]
        · have hz_mem : RTFMem inst st'
              ((Data.havoc dischargeCode
                (((Data.havoc outerBody x v m).set rAddr
                  (4 + 2 * inst.n * inst.n + 3 * inst.n + st.done.length)).set rU u.val) v₁ m₁).set
                rPos (st.done.length + 1)) :=
            { hinv := hinv'
              hca := by
                rw [show st'.ca = d.ca by simp [st', hrel_f], Data.set_mem, Data.havoc_mem]
                exact hdca
              hord := by
                rw [show st'.done = st.done ++ [u] by simp [st', hrel_f],
                  show st'.todo = rest by simp [st', hrel_f]]
                exact
                  { hrPos := by simp [List.length_append]
                    hlen := by simpa [List.append_assoc] using hy₂_ord.hlen
                    hmem := fun i hi => by
                      have hm := hy₂_ord.hmem i (by simpa [List.append_assoc] using hi)
                      simp only [Data.set_mem]
                      simpa only [List.append_assoc, List.singleton_append] using hm } }
          have hbound := hpot_z_step _ 3 hz_mem (by simp [hrel_f])
          exact ⟨⟨fun a ha => by
              simp only [Data.set_mem, Data.havoc_mem]
              exact (hdtop a (Or.inl ha)).trans (hylow a ha),
            st', hz_mem, hrca.symm.trans hr_eq⟩, by omega⟩
        · exact fits_of_addr hw (by omega)
    · exact fits_of_addr hw (by omega)
  · intro v m ⟨hylow, st_end, hst_end_mem, hr_end_eq⟩ hstop
    wram_simp [Cond.holds_lt, hx.hrLim, ite_eq_right hst] at hstop
    have htodo_nil : st_end.todo = [] := by
      have h1 := hst_end_mem.hord.hlen
      have h2 := hst_end_mem.hord.hrPos
      wram_simp at h2; rw [List.length_append] at h1
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hca_eq : st_end.ca = r₀.2.ca := by
      rw [← hr_end_eq, rtfLoop.eq_def]; dsimp only; rw [htodo_nil]
    obtain ⟨_, _, _, _, hrel_le, _, _, hops_le⟩ :=
      relabelToFrontDense_correct (N := inst.toNetwork) hst
    have hout_of := out_eq_ofState inst hst
    have hpot0 : curPotential (defaultAdj inst.n) st₀.ca ≤ 2 * inst.n ^ 3 := by
      change curPotential (defaultAdj inst.n)
          (CAState.init inst.toNetwork (defaultAdj inst.n)) ≤ 2 * inst.n ^ 3
      simpa [Fintype.card_fin] using
        curPotential_init_le_of_nodup (N := inst.toNetwork) (adj := defaultAdj inst.n)
          fun _ => List.nodup_finRange inst.n
    have hmeas0 : rtfMeasure (Fin inst.n) st₀ ≤ 2 * inst.n ^ 3 := by
      simpa [Fintype.card_fin] using
        rtfMeasure_init_le (N := inst.toNetwork) (defaultAdj inst.n)
          (nodup_nonTermFin inst.toNetwork) (mem_nonTermFin inst.toNetwork) hst
    have hbound : outerPot inst x + 2 ≤ 590 * inst.n ^ 3 + 76 * inst.n ^ 2 + 2 := by
      rw [outerPot_eq inst hxrtf,
        show r₀.1 = inst.out.ops by rw [hout_of]; rfl,
        show st₀.ca.pr = PushRelabel.init inst.toNetwork from rfl]
      exact outerPot_init_le inst.n _ _ _ _ hrel_le hpot0 hmeas0 hops_le
    have hnot_act : ∀ v : Fin inst.n, ¬ r₀.2.ca.pr.flow.IsActive v := by
      rw [← hca_eq]; intro v hv
      have hm := (hst_end_mem.hinv.mem_iff v).mpr ⟨hv.1, hv.2.1⟩
      rw [htodo_nil, List.append_nil] at hm
      exact hst_end_mem.hinv.done_inactive v hm hv
    exact ⟨hbound, hca_eq ▸ hst_end_mem.hinv.caInv, hnot_act, hca_eq ▸ hst_end_mem.hca, hylow⟩

end OuterLowering

/-! ### Output extraction and main Word-RAM correctness / complexity theorems -/

section OutputAndMain

private theorem cutAndOutputCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x)
    (hcaInv : CAInv (defaultAdj inst.n) (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
      (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork))).2.ca)
    (hnot_act : ∀ v : Fin inst.n, ¬ (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
      (RTFState.init inst.toNetwork (defaultAdj inst.n)
        (nonTermFin inst.toNetwork))).2.ca.pr.flow.IsActive v)
    (hxca : CAMem inst (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
      (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork))).2.ca x.mem) :
    ∃ y, ExecWithin w cutAndOutputCode x y (19 * inst.n * inst.n + 24 * inst.n + 20) ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hn := inst.n_pos
  have hn_sq : inst.n ≤ inst.n * inst.n := Nat.le_mul_self inst.n
  have h2nn := two_mul_sq inst.n
  have h4nn := four_mul_sq inst.n
  have h2n := two_le_n_of_ne inst hst
  have ht_lt := inst.t.isLt
  have hout_of := out_eq_ofState inst hst
  set st_end := (rtfLoop (defaultAdj inst.n) id id (rtfFuel (Fin inst.n))
    (RTFState.init inst.toNetwork (defaultAdj inst.n) (nonTermFin inst.toNetwork))).2
  have hz : ∀ v, v ≠ inst.s → v ≠ inst.t → st_end.ca.pr.flow.excess v = 0 :=
    excess_eq_zero_of_forall_not_isActive _ hnot_act
  have hz' : ∀ v, v ≠ inst.toNetwork.s → v ≠ inst.toNetwork.t → st_end.ca.pr.flow.excess v = 0 :=
    hz
  have hval := hcaInv.prInv.valid
  have hout_flow : inst.out.flow = st_end.ca.pr.flow.toFlow hz' := by
    rw [hout_of]; simp only [RelabelToFrontOutput.ofState]; rw [dite_eq_left hz']
  have hout_cut : inst.out.cut = gapCut st_end.ca.pr.height := by rw [hout_of]; rfl
  have hflow_val : inst.maxFlowValue = (st_end.ca.pr.flow.excess inst.t).toNat := by
    have h1 := inst.natCast_maxFlowValue
    have h2 : inst.out.flow.value = st_end.ca.pr.flow.excess inst.t :=
      hout_flow ▸ excess_sink_eq_value inst st_end.ca.pr.flow hst hz
    omega
  let h := st_end.ca.pr.height
  let EmptyLevel (j : ℕ) : Prop := 0 < j ∧ j < inst.n ∧ ∀ v : Fin inst.n, h v ≠ j
  let GInv (y : Data 32) : Prop :=
    y.mem = x.mem ∧ y.regs rCur < inst.n ∧ y.regs rMinH ≤ inst.n ∧
    (y.regs rMinH = inst.n → ∀ j, y.regs rCur < j → ¬ EmptyLevel j) ∧
    (y.regs rMinH < inst.n → y.regs rCur < y.regs rMinH ∧ EmptyLevel (y.regs rMinH) ∧
      ∀ j, y.regs rCur < j → j < y.regs rMinH → ¬ EmptyLevel j)
  refine WP.exists_execWithin ?_
  wram_exec * [cutAndOutputCode, cutPfx, hxca.hexcess inst.t hst.symm, ← hflow_val]
  · refine WP.loop_invariant (T := 8 * inst.n + 8) GInv (fun y => y.regs rCur) ?_ ?_ ?_
    · wram_simp [GInv, Data.set_mem]
      exact ⟨by omega, le_rfl, fun _ j hj₁ ⟨_, hj₂, _⟩ => by omega, False.elim⟩
    · intro v₁ m₁ ⟨hymem, hycur_lt, hymin_le, hym_eq, hym_lt⟩ hc
      wram_simp [Cond.holds_lt, hx.hzero] at hymem hycur_lt hymin_le hym_eq hym_lt hc
      subst hymem
      set k := v₁ rCur
      let SInv (idx : ℕ) (s : Data 32) : Prop :=
        s.mem = x.mem ∧
        (s.regs rRel = 0 ∧ (∀ v : Fin inst.n, v.val < idx → h v ≠ k) ∨
         s.regs rRel = 1 ∧ (∃ v : Fin inst.n, v.val < idx ∧ h v = k))
      wram_exec * [gapOuterBody]
      refine WP.loop_count (N := inst.n) (T := 6) SInv (by decide) (by wram_simp *)
        (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
      · wram_simp [SInv, Data.set_mem]; exact Or.inl fun _ h => h.elim
      · intro idx hidx_lt v₂ m₂ hidx ⟨hsmem, hsrel⟩
        wram_simp at hidx hsmem hsrel
        subst hsmem
        let v : Fin inst.n := ⟨idx, hidx_lt⟩
        have hhv : x.mem (4 + 2 * inst.n * inst.n + inst.n + idx) = h v := hxca.hheight v
        wram_exec * [scanGapInner, hidx, hhv]
        · wram_simp [SInv, Data.set_mem]
          exact Or.inr ⟨v, by simp [v], hc⟩
        · wram_simp [SInv, Data.set_mem]
          rcases hsrel with ⟨hr0, hall⟩ | ⟨hr1, w, hw_lt, hwk⟩
          · exact Or.inl ⟨hr0, fun w hw_lt => (Nat.lt_succ_iff_lt_or_eq.mp hw_lt).elim
              (hall w) fun hweq => (show w = v from Fin.ext hweq) ▸ hc⟩
          · exact Or.inr ⟨hr1, w, Nat.lt_succ_of_lt hw_lt, hwk⟩
        all_goals exact fits_of_addr hw (by omega)
      · intro v₂ m₂ _ ⟨hsmem, hsrel⟩
        wram_simp at hsmem hsrel
        subst hsmem
        rcases hsrel with ⟨hr0, hall⟩ | ⟨hr1, v, _, hvk⟩
        · wram_exec * [gapTail, hr0]
          · wram_simp [GInv, Data.set_mem]
            exact ⟨⟨by omega, by omega, fun h => absurd h hycur_lt.ne,
              fun _ => ⟨by omega, ⟨by omega, hycur_lt, fun v => hall v v.isLt⟩,
                fun _ hj₁ hj₂ => by omega⟩⟩, by omega⟩
          · exact fits_of_addr hw (by omega)
        · have hne_emp : ¬ EmptyLevel k := fun ⟨_, _, hne⟩ => hne v hvk
          wram_exec * [gapTail, hr1]
          · wram_simp [GInv, Data.set_mem]
            refine ⟨⟨by omega, hymin_le,
              fun hm j hj₁ => (Nat.lt_or_eq_of_le (Nat.le_of_pred_lt hj₁)).elim
                (hym_eq hm j) fun hkj => hkj ▸ hne_emp,
              fun hm => ?_⟩, by omega⟩
            obtain ⟨h1, h2, h3⟩ := hym_lt hm
            exact ⟨by omega, h2, fun j hj₁ hj₂ => (Nat.lt_or_eq_of_le (Nat.le_of_pred_lt hj₁)).elim
              (fun hkj => h3 j hkj hj₂) fun hkj => hkj ▸ hne_emp⟩
          · exact fits_of_addr hw (by omega)
    · intro v₁ m₁ ⟨hmem, hcur_lt, hmin_le, hmeq, hmlt⟩ hgap_stop
      wram_simp [Cond.holds_lt, hx.hzero] at hmem hcur_lt hmin_le hmeq hmlt hgap_stop
      subst hmem
      have hk0 : v₁ rCur = 0 := by omega
      have hgap_eq : v₁ rMinH = gapLevel h := by
        obtain ⟨g, hg0, hgn, hgne⟩ := hval.exists_gap
        have hnot_n : v₁ rMinH ≠ inst.n := fun heq =>
          hmeq heq g (by omega) ⟨hg0, by simpa using hgn, hgne⟩
        obtain ⟨hm0, hm_emp, hmin⟩ := hmlt (by omega)
        have hle1 := gapLevel_minimal hm_emp.1 (by simpa using hm_emp.2.1) hm_emp.2.2
        obtain ⟨hg_0, hg_lt, hg_ne⟩ := hval.gapLevel_spec
        have hle2 : v₁ rMinH ≤ gapLevel h := by_contra fun hlt =>
          hmin (gapLevel h) (by simpa [hk0] using hg_0) (by omega)
            ⟨hg_0, by simpa using hg_lt, hg_ne⟩
        omega
      wram_exec * [cutHdr]
      · set m₃ := Function.update (Function.update x.mem (4 + 2 * inst.n * inst.n + 4 * inst.n)
            (inst.n + inst.n * inst.n + 1)) (4 + 2 * inst.n * inst.n + 4 * inst.n + 1)
            inst.maxFlowValue
        let PCut (k : ℕ) (s : Data 32) : Prop :=
          (∀ a, a < 4 + 2 * inst.n * inst.n + 4 * inst.n + 2 → s.mem a = m₃ a) ∧
          (∀ v : Fin inst.n, v.val < k →
            s.mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + v.val) =
              if v ∈ inst.out.cut then 1 else 0)
        refine WP.loop_count (N := inst.n) (T := 8) PCut (by decide) (by wram_simp *)
          (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
        · wram_simp [PCut, Data.set_mem, Data.write_mem]
          exact ⟨fun _ _ => rfl, fun _ h => h.elim⟩
        · intro k hk v₂ m₂ hidx ⟨hslow, hscut⟩
          wram_simp at hidx hslow hscut
          let v : Fin inst.n := ⟨k, hk⟩
          have hhv : m₂ (4 + 2 * inst.n * inst.n + inst.n + k) = h v := by
            rw [hslow _ (by omega)]; dsimp only [m₃]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hxca.hheight v
          have hv_in : v ∈ inst.out.cut ↔ gapLevel h < h v := by rw [hout_cut, mem_gapCut]
          wram_exec * [writeCutBody, hidx, hhv, hgap_eq]
          · wram_simp [PCut, Data.set_mem, Data.write_mem]
            refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hslow a ha,
              fun w hw_lt => by
                by_cases hwv : w.val = k
                · obtain rfl : w = v := Fin.ext hwv
                  rw [show v.val = k from rfl, Function.update_self,
                    ite_eq_left (hv_in.mpr (show gapLevel h < h v from hc))]
                · rw [Function.update_of_ne (by omega)]; exact hscut w (by omega)⟩
          · wram_simp [PCut, Data.set_mem, Data.write_mem]
            refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hslow a ha,
              fun w hw_lt => by
                by_cases hwv : w.val = k
                · obtain rfl : w = v := Fin.ext hwv
                  rw [show v.val = k from rfl, Function.update_self,
                    ite_eq_right (mt hv_in.mp (show ¬gapLevel h < h v from hc))]
                · rw [Function.update_of_ne (by omega)]; exact hscut w (by omega)⟩
          all_goals exact fits_of_addr hw (by omega)
        · intro v₂ m₂ _ ⟨hx₄_low, hx₄_cut⟩
          wram_simp at hx₄_low hx₄_cut
          wram_exec *
          let PFlow (k : ℕ) (s : Data 32) : Prop :=
            (∀ a, a < 4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + inst.n → s.mem a = m₂ a) ∧
            (∀ u v : Fin inst.n, u.val * inst.n + v.val < k →
              s.mem (4 + 2 * inst.n * inst.n + 4 * inst.n + 2 + inst.n + (u.val * inst.n + v.val)) =
                inst.out.flow u v)
          refine WP.loop_count (N := inst.n * inst.n) (T := 7) PFlow (by decide) (by wram_simp *)
            (by wram_simp; exact Nat.zero_le _) ?_ ?_ ?_
          · wram_simp [PFlow, Data.set_mem]
            exact ⟨fun _ _ => trivial, fun _ _ h => h.elim⟩
          · intro k hk v₃ m₃' hidx ⟨hslow, hsfl⟩
            wram_simp at hidx hslow hsfl
            let u : Fin inst.n := ⟨k / inst.n, Nat.div_lt_of_lt_mul hk⟩
            let v : Fin inst.n := ⟨k % inst.n, Nat.mod_lt _ hn⟩
            have hk_eq : u.val * inst.n + v.val = k := by
              simpa [u, v, Nat.mul_comm] using Nat.div_add_mod k inst.n
            have hfl_val : m₃' (4 + inst.n * inst.n + k) = inst.out.flow u v := by
              rw [hslow _ (by omega), hx₄_low _ (by omega)]
              dsimp only [m₃]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                ← hk_eq, hxca.hflow u v, hout_flow]
              rfl
            wram_exec * [copyFlowBody, hidx, hfl_val]
            · wram_simp [PFlow, Data.set_mem, Data.write_mem]
              refine ⟨fun a ha => by rw [Function.update_of_ne (by omega)]; exact hslow a ha,
                fun a b hab => by
                  by_cases hkeq : a.val * inst.n + b.val = k
                  · obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp (hkeq.trans hk_eq.symm)
                    rw [hk_eq, Function.update_self]
                  · rw [Function.update_of_ne (by omega)]; exact hsfl a b (by omega)⟩
            all_goals exact fits_of_addr hw (by omega)
          · intro v₃ m₃' _ ⟨hy_low, hy_fl⟩
            wram_simp at hy_low hy_fl
            wram_simp *
            refine ⟨?_, ?_⟩
            · have := Nat.mul_le_mul_right (8 * inst.n + 8 + 2) (Nat.sub_le inst.n 1)
              nlinarith
            · exact outputList_eq_answerWords inst m₃'
                (by rw [hy_low _ (by omega), hx₄_low _ (by omega)]; dsimp only [m₃]
                    rw [Function.update_of_ne (by omega), Function.update_self]; omega)
                (by rw [hy_low _ (by omega), hx₄_low _ (by omega)]; dsimp only [m₃]
                    rw [Function.update_self])
                (fun v => by rw [hy_low _ (by have := v.isLt; omega)]; exact hx₄_cut v v.isLt)
                (fun u v => hy_fl u v (List.mul_add_lt_sq u.isLt v.isLt))
      all_goals exact fits_of_addr hw (by omega)
  all_goals exact fits_of_addr hw (by omega)

/-- Structured execution of `solver` completes within `prTime inst.n - 1` instructions at any
word width admitting `inst.wordBound`, writing `inst.answerWords` at `outBase` and
`inst.maxFlowValue` in register `acc`. -/
private theorem solver_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w solver (Data.init inst.encode) y (prTime inst.n - 1) ∧
      y.regs outBase = 4 + 2 * inst.n * inst.n + 4 * inst.n ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hn := inst.n_pos
  have hsub : 720 * inst.n ^ 3 + 40 - 1 = 720 * inst.n ^ 3 + 39 := by omega
  refine WP.exists_execWithin ?_
  unfold solver
  refine WP.seq ?_
  wram_call (setupCode_spec inst hw) with y₁ hy₁_ctx
  by_cases hst : inst.s = inst.t
  · refine WP.branch (fun _ => ?_)
      (fun h => absurd (by simp [Cond.holds_eq, hy₁_ctx.hrs, hy₁_ctx.hrt, hst]) h)
    wram_call (zeroOutCode_spec inst hw hst hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_acc, hy₂_out⟩
    refine ⟨?_, hy₂_ctx.houtBase, hy₂_acc, hy₂_out⟩
    unfold prTime; rw [hsub]
    have : inst.n * inst.n ≤ inst.n ^ 3 := calc
      inst.n * inst.n = 1 * (inst.n * inst.n) := by ring
      _ ≤ inst.n * (inst.n * inst.n) := Nat.mul_le_mul_right _ hn
      _ = inst.n ^ 3 := by ring
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) inst.n]
  · refine WP.branch
      (fun h => absurd (Fin.ext (by simpa [Cond.holds_eq, hy₁_ctx.hrs, hy₁_ctx.hrt] using h)) hst)
      (fun _ => ?_)
    have h2n := two_le_n_of_ne inst hst
    refine WP.seq ?_
    wram_call (initNonTermCode_spec inst hw hst hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_rtf⟩
    refine WP.seq ?_
    wram_call (outerCode_spec inst hw hst hy₂_ctx hy₂_rtf) framed with v₃ m₃
      ⟨hcaInv, hnot_act, hy₃_ca, hy₃_low⟩
    have hy₃_ctx : CtxInv inst (Data.havoc outerCode y₂ v₃ m₃) := by struct_frame hy₂_ctx
    wram_call (cutAndOutputCode_spec inst hw hst hy₃_ctx hcaInv hnot_act
      (by simpa only [Data.havoc_mem] using hy₃_ca)) framed with v₄ m₄ ⟨hy₄_acc, hy₄_out⟩
    refine ⟨?_, by wram_simp [hy₂_ctx.houtBase], hy₄_acc, hy₄_out⟩
    unfold prTime; rw [hsub]; nlinarith

/-- **`O(|V|³)` Word-RAM relabel-to-front maximum flow & minimum gap cut (`ExecutesList`).**
For any instance `inst` and word width `w` satisfying `Fits w inst.wordBound`, `program` halts
within `prTime inst.n = 720 * n ^ 3 + 40` instructions (final `halt` included) and outputs
`inst.answerWords = [maxFlowValue, cutIndicators..., flowMatrix...]`. -/
theorem program_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps ≤ prTime inst.n,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, _, hylist⟩ := solver_spec inst hw
  have hfit_out : Fits w (y.regs outBase + (outputList y.mem (y.regs outBase)).length) := by
    rw [hylist, hyout, inst.length_answerWords]
    exact fits_of_addr hw (by have := inst.n_pos; nlinarith)
  refine ⟨steps + 1, by unfold prTime at hsteps ⊢; omega, ?_⟩
  have hex := hexec.executesList outBase hfit_out
  rwa [hylist] at hex

/-- Fixed-program `Program.ComputesListInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.answerWords` (`maxFlowValue`, minimum gap cut, and maximum flow matrix). -/
theorem computesListInTime_pushRelabel :
    program.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.answerWords := by
  intro inst w hw _
  obtain ⟨steps, hle, hex⟩ := program_spec inst hw
  exact ⟨steps, hex, hle⟩

/-- **`O(|V|³)` Word-RAM scalar maximum-flow value (`Executes`).** -/
theorem executes_maxFlowValue (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps, Executes w flowProgram (.init inst.encode) inst.maxFlowValue steps ∧
      steps ≤ prTime inst.n := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, _, hyacc, _⟩ := solver_spec inst hw
  refine ⟨steps + 1, hyacc ▸ hexec.executes acc, ?_⟩
  unfold prTime at hsteps ⊢
  omega

/-- Fixed-program `Program.ComputesInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.maxFlowValue`. -/
theorem computesInTime_maxFlowValue :
    flowProgram.ComputesInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.maxFlowValue :=
  fun inst _ hw _ => executes_maxFlowValue inst hw

/-- `program` does not inspect the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  decide +kernel

/-- `flowProgram` does not inspect the word width (`width%`). -/
theorem not_readsWidth_flowProgram : ¬ flowProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `flowProgram` is deterministic (`rand`-free). -/
theorem isRandFree_flowProgram : flowProgram.IsRandFree := by
  rw [flowProgram, Code.isRandFree_program]
  decide +kernel

end OutputAndMain

end Cslib.Algorithms.WordRAM.PushRelabel
