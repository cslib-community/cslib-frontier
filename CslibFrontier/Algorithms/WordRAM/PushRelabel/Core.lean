/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.RelabelToFront
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core definitions, input/output encodings, and time budget for Word-RAM relabel-to-front

Public problem instance type (`Instance`), pure relabel-to-front output and optimal value bridges
(`toNetwork`, `maxCap`, `out`, `maxFlowValue`, `answerWords`), Word-RAM input encoding and word
bound (`encode`, `wordBound`), explicit `O(n³)` instruction budget (`prTime`), and output register
designations (`outBase`, `acc`) for `Cslib.Algorithms.WordRAM.PushRelabel`.
-/

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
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
@[expose] def toNetwork (inst : Instance) : Network (Fin inst.n) where
  cap := inst.cap
  s := inst.s
  t := inst.t

/-- Maximum single-arc capacity in `inst`. -/
@[expose] def maxCap (inst : Instance) : ℕ :=
  Finset.univ.sup fun p : Fin inst.n × Fin inst.n => inst.cap p.1 p.2

theorem cap_le_maxCap (inst : Instance) (u v : Fin inst.n) : inst.cap u v ≤ inst.maxCap :=
  Finset.le_sup (f := fun p : Fin inst.n × Fin inst.n => inst.cap p.1 p.2)
    (Finset.mem_univ (u, v))

/-- Canonical pure relabel-to-front output on `inst`. -/
@[expose] def out (inst : Instance) : RelabelToFrontOutput inst.toNetwork :=
  relabelToFrontDense inst.toNetwork

/-- Optimal integer maximum-flow value as a natural number. -/
@[expose] def maxFlowValue (inst : Instance) : ℕ :=
  inst.out.flow.value.toNat

/-- Encoded output word list `[maxFlowValue, cutIndicators..., flowMatrix...]`: length
`1 + n + n * n`, where entry `1 + v` is `1` iff `v ∈ inst.out.cut` and entry
`1 + n + u * n + v` is `inst.out.flow u v`. -/
@[expose] def answerWords (inst : Instance) : List ℕ :=
  inst.maxFlowValue ::
    ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0) ++
      (List.finRange inst.n).flatMap fun u =>
        (List.finRange inst.n).map fun v => inst.out.flow u v)

/-- Word-RAM input encoding `n :: s :: t :: flattenMatrix cap`, of length `3 + n * n`. -/
@[expose] def encode (inst : Instance) : List ℕ :=
  inst.n :: inst.s.val :: inst.t.val ::
    (List.finRange inst.n).flatMap fun u =>
      (List.finRange inst.n).map fun v => inst.cap u v

/-- Word-size envelope (`O(n² + n * maxCap)`), so `w = O(log n + log maxCap)` suffices. -/
@[expose] def wordBound (inst : Instance) : ℕ :=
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

theorem inputFits_encode (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    InputFits w inst.encode := by
  refine InputFits.flatMap_finRange [inst.n, inst.s.val, inst.t.val]
    (fun u v => inst.cap u v)
    (hw.of_le (by
      unfold wordBound
      dsimp only [List.length]
      nlinarith [inst.s.pos])) ?_
    fun u v => hw.of_le (by
      unfold wordBound
      nlinarith [inst.cap_le_maxCap u v, inst.s.pos])
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact hw.of_le (by
      unfold wordBound
      nlinarith [inst.s.pos])
  · exact hw.of_le (by
      have := inst.s.isLt
      unfold wordBound
      omega)
  · exact hw.of_le (by
      have := inst.t.isLt
      unfold wordBound
      omega)

end Instance

/-- Explicit `O(n³)` instruction-count bound for Word-RAM relabel-to-front. -/
@[expose] def prTime (n : ℕ) : ℕ :=
  720 * n ^ 3 + 40

/-- Register holding the base output address `[len, maxFlowValue, cut..., flow...]`. -/
abbrev outBase : Fin 32 := 14

/-- Output accumulator register holding `maxFlowValue`. -/
abbrev acc : Fin 32 := 31

end Cslib.Algorithms.WordRAM.PushRelabel
