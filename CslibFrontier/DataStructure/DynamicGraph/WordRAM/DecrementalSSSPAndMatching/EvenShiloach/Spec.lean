/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Tactic.WramOmega

/-!
# Even–Shiloach Decremental Bounded-Distance SSSP: Public Specification and Calling Convention

This module defines the public abstract specification, Word-RAM space/charge bounds, and
register-level calling convention (`evenShiloachEncode`, `evenShiloachArgMatch`,
`evenShiloachDecode`) for the deterministic Even–Shiloach decremental bounded-distance
shortest-path data structure [EvenShiloach1981] over positively weighted directed multigraphs.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.WeightedArc`, `DecrementalSSSPState`, `DecrementalSSSPOp`,
  `decrementalValid`, `WeightedReach`, `reachWithin`, `exactTruncatedDist`, `decrementalStep`,
  `decrementalSSSPSpec`: two-phase decremental bounded-distance SSSP specification.
* `Cslib.DataStructure.DynamicGraph.rES`, `evenShiloachSpace`, `esQueueCredit`, `esVertCredit`,
  `esOutCredit`, `esInCredit`, `evenShiloachCharge`: register count, arena footprint, and
  amortized instruction charges.
* `Cslib.DataStructure.DynamicGraph.evenShiloachEncode`, `evenShiloachArgMatch`,
  `evenShiloachDecode`: standalone and inline Word-RAM calling convention.

## Main results

* `Cslib.DataStructure.DynamicGraph.exactTruncatedDist_le`, `exactTruncatedDist_source`,
  `exactTruncatedDist_le_of_weightedReach`, `weightedReach_exactTruncatedDist`: basic bounds and
  walk witnesses for exact truncated shortest-path distances.

## Implementation notes

* Separating the public specification and calling convention from the internal Word-RAM program
  and representation invariants (`EvenShiloach.Program`) allows `EvenShiloach.Finalize` and the
  umbrella module `DecrementalSSSPAndMatching` to re-export only the stable public interface.

## References

* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [S. Even and Y. Shiloach, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM

/-! ### Decremental Bounded-Distance Weighted SSSP Specification -/

/-- A directed positively weighted edge record on `Fin n`. -/
structure WeightedArc (n : ℕ) where
  /-- Source vertex of the directed arc. -/
  src : Fin n
  /-- Destination vertex of the directed arc. -/
  dst : Fin n
  /-- Positive integer weight of the directed arc. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Abstract state of a decremental weighted multigraph on `Fin n` with handle capacity `mCap`,
source `source`, distance cap `capD`, and two-phase lock flag `locked` (`false` during initial
edge loading, `true` during decremental updates and queries). -/
structure DecrementalSSSPState (n mCap : ℕ) where
  /-- Distinguished shortest-path source vertex. -/
  source : Fin n
  /-- Distance truncation cap `D`; distances `> D` are reported as `D + 1`. -/
  capD : ℕ
  /-- `false` during initial graph loading, `true` once locked into decremental mode. -/
  locked : Bool
  /-- Active edge table indexed by handle `Fin mCap`. -/
  edges : Fin mCap → Option (WeightedArc n)

/-- Initial empty building-phase state for `n` vertices, `mCap` handles, cap `capD`, and
source `source`. -/
@[expose] def DecrementalSSSPState.empty (n mCap capD : ℕ) (source : Fin n) :
    DecrementalSSSPState n mCap where
  source := source
  capD := capD
  locked := false
  edges _ := none

/-- Operations supported by the two-phase decremental bounded-distance SSSP interface. -/
inductive DecrementalSSSPOp (n mCap : ℕ) where
  /-- Insert an initial edge handle before `finalize` (building phase only). -/
  | loadEdge (eid : Fin mCap) (src dst : Fin n) (weight : ℕ)
  /-- Lock the graph and compute the initial shortest-path tree (building phase only). -/
  | finalize
  /-- Delete an active edge handle (decremental phase only). -/
  | deleteEdge (eid : Fin mCap)
  /-- Strictly increase the weight of an active edge handle (decremental phase only). -/
  | increaseWeight (eid : Fin mCap) (newWeight : ℕ)
  /-- Query the exact truncated distance `min (dist_G(source, v)) (capD + 1)`. -/
  | queryDist (v : Fin n)
  deriving DecidableEq, Repr

/-- Result types of `DecrementalSSSPOp`: unit for updates, exact capped distance in `[0, D + 1]`
for `queryDist`. -/
abbrev DecrementalSSSPOp.Result {n mCap : ℕ} : DecrementalSSSPOp n mCap → Type
  | .loadEdge _ _ _ _ => PUnit
  | .finalize => PUnit
  | .deleteEdge _ => PUnit
  | .increaseWeight _ _ => PUnit
  | .queryDist _ => ℕ

/-- Admissibility precondition with weight upper bound `WMax`: edges are loaded only while
unlocked (`locked = false`) with positive weights `≤ WMax`; decremental updates and queries run
after `finalize` (`locked = true`). -/
@[expose] def decrementalValid {n mCap : ℕ} (WMax : ℕ) (s : DecrementalSSSPState n mCap) :
    DecrementalSSSPOp n mCap → Prop
  | .loadEdge eid _ _ w => s.locked = false ∧ (s.edges eid).isNone ∧ 0 < w ∧ w ≤ WMax
  | .finalize => s.locked = false
  | .deleteEdge eid => s.locked = true ∧ (s.edges eid).isSome
  | .increaseWeight eid w' =>
      s.locked = true ∧
      match s.edges eid with
      | some arc => 0 < arc.weight ∧ arc.weight < w' ∧ w' ≤ WMax
      | none => False
  | .queryDist _ => s.locked = true

/-- Directed weighted reachability from `s.source` with total path weight `d ≤ s.capD`. -/
inductive WeightedReach {n mCap : ℕ} (s : DecrementalSSSPState n mCap) : Fin n → ℕ → Prop where
  | refl : WeightedReach s s.source 0
  | step {u v : Fin n} {d : ℕ} (eid : Fin mCap) (arc : WeightedArc n) :
      WeightedReach s u d → s.edges eid = some arc → arc.src = u → arc.dst = v →
      0 < arc.weight → d + arc.weight ≤ s.capD → WeightedReach s v (d + arc.weight)

/-- Computable bounded-weight reachability predicate `reachWithin s d v`, deciding whether there
exists a positive-weight walk from `s.source` to `v` of exact total weight `d`. -/
@[expose] def reachWithin {n mCap : ℕ} (s : DecrementalSSSPState n mCap) : ℕ → Fin n → Bool
  | 0, v => decide (v = s.source)
  | d + 1, v =>
      (List.finRange mCap).any fun eid =>
        match s.edges eid with
        | some arc =>
            if _ : arc.dst = v ∧ 0 < arc.weight ∧ arc.weight ≤ d + 1 then
              reachWithin s (d + 1 - arc.weight) arc.src
            else false
        | none => false
termination_by d => d
decreasing_by omega

/-- Exact truncated shortest-path distance `min (dist_G(source, v)) (capD + 1)` on `s`. -/
@[expose] def exactTruncatedDist {n mCap : ℕ} (s : DecrementalSSSPState n mCap) (v : Fin n) : ℕ :=
  Finset.min'
    ((Finset.range (s.capD + 2)).filter fun d =>
      d = s.capD + 1 ∨ (d ≤ s.capD ∧ reachWithin s d v = true))
    ⟨s.capD + 1, by simp⟩

private theorem weightedReach_le_capD {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {v : Fin n} {d : ℕ} (h : WeightedReach s v d) : d ≤ s.capD := by
  cases h with
  | refl => exact Nat.zero_le _
  | step _ _ _ _ _ _ _ hle => exact hle

private theorem reachWithin_eq_true_iff {n mCap : ℕ} (s : DecrementalSSSPState n mCap) :
    ∀ d (v : Fin n), d ≤ s.capD → (reachWithin s d v = true ↔ WeightedReach s v d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro v hd
    cases d with
    | zero =>
      simp only [reachWithin, decide_eq_true_eq]
      constructor
      · intro hv
        subst hv
        exact WeightedReach.refl
      · intro h
        generalize hd0 : (0 : ℕ) = k at h
        cases h with
        | refl => rfl
        | step _ _ _ _ _ _ hw _ => omega
    | succ d' =>
      rw [reachWithin]
      simp only [List.any_eq_true, List.mem_finRange, true_and]
      constructor
      · rintro ⟨eid, heid⟩
        cases hopt : s.edges eid with
        | none => simp [hopt] at heid
        | some arc =>
          simp only [hopt] at heid
          by_cases hcond : arc.dst = v ∧ 0 < arc.weight ∧ arc.weight ≤ d' + 1
          · rw [dite_eq_left hcond] at heid
            obtain ⟨hdst, hpos, hle⟩ := hcond
            have hlt : d' + 1 - arc.weight < d' + 1 := by omega
            have hleD : d' + 1 - arc.weight ≤ s.capD := by omega
            have hsub := (ih _ hlt arc.src hleD).mp heid
            have hsum : d' + 1 - arc.weight + arc.weight = d' + 1 := by omega
            rw [← hsum]
            exact WeightedReach.step eid arc hsub hopt rfl hdst hpos (by omega)
          · rw [dite_eq_right hcond] at heid
            cases heid
      · intro h
        generalize hd1 : d' + 1 = k at h
        cases h with
        | refl => omega
        | step eid arc hu hopt hsrc hdst hpos hle =>
          rename_i u d₀
          refine ⟨eid, ?_⟩
          simp only [hopt]
          rw [dite_eq_left ⟨hdst, hpos, by omega⟩, Nat.add_sub_cancel, hsrc]
          exact (ih d₀ (by omega) u (weightedReach_le_capD hu)).mpr hu

/-- `exactTruncatedDist s v` is always at most `s.capD + 1`. -/
theorem exactTruncatedDist_le {n mCap : ℕ} (s : DecrementalSSSPState n mCap) (v : Fin n) :
    exactTruncatedDist s v ≤ s.capD + 1 :=
  Finset.min'_le _ _ (by simp)

/-- `exactTruncatedDist s s.source = 0`. -/
theorem exactTruncatedDist_source {n mCap : ℕ} (s : DecrementalSSSPState n mCap) :
    exactTruncatedDist s s.source = 0 := by
  have hle : exactTruncatedDist s s.source ≤ 0 := by
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Or.inr ⟨Nat.zero_le _, by simp [reachWithin]⟩⟩
  omega

/-- Any `WeightedReach s v d` upper-bounds `exactTruncatedDist s v`. -/
theorem exactTruncatedDist_le_of_weightedReach {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {v : Fin n} {d : ℕ} (h : WeightedReach s v d) :
    exactTruncatedDist s v ≤ d := by
  have hd : d ≤ s.capD := weightedReach_le_capD h
  apply Finset.min'_le
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, Or.inr ⟨hd, (reachWithin_eq_true_iff s d v hd).mpr h⟩⟩

/-- If `exactTruncatedDist s v ≤ s.capD`, then `v` is reachable at exact weight
`exactTruncatedDist s v`. -/
theorem weightedReach_exactTruncatedDist {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {v : Fin n} (hle : exactTruncatedDist s v ≤ s.capD) :
    WeightedReach s v (exactTruncatedDist s v) := by
  have hmem := Finset.min'_mem
    ((Finset.range (s.capD + 2)).filter fun d =>
      d = s.capD + 1 ∨ (d ≤ s.capD ∧ reachWithin s d v = true))
    ⟨s.capD + 1, by simp⟩
  simp only [exactTruncatedDist] at hle
  simp only [Finset.mem_filter, Finset.mem_range] at hmem
  rcases hmem.right with hcap | ⟨hd, hreach⟩
  · exact absurd hcap (by omega)
  · exact (reachWithin_eq_true_iff s _ v hd).mp hreach

/-- Deterministic transition function of `DecrementalSSSP`. -/
@[expose] def decrementalStep {n mCap : ℕ} (s : DecrementalSSSPState n mCap) :
    (o : DecrementalSSSPOp n mCap) → DecrementalSSSPState n mCap × o.Result
  | .loadEdge eid u v w =>
      ({ s with edges := Function.update s.edges eid (some ⟨u, v, w⟩) }, PUnit.unit)
  | .finalize => ({ s with locked := true }, PUnit.unit)
  | .deleteEdge eid => ({ s with edges := Function.update s.edges eid none }, PUnit.unit)
  | .increaseWeight eid w' =>
      let nextEdges := match s.edges eid with
        | some arc => Function.update s.edges eid (some { arc with weight := w' })
        | none => s.edges
      ({ s with edges := nextEdges }, PUnit.unit)
  | .queryDist v => (s, exactTruncatedDist s v)

/-- Canonical `StateTransitionSpec` for two-phase decremental bounded-distance SSSP. -/
abbrev decrementalSSSPSpec (n mCap WMax : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn (decrementalStep (n := n) (mCap := mCap)) (decrementalValid WMax)

/-! ### Even–Shiloach Resource Bounds and Calling Convention -/

/-- Register count of the Even-Shiloach machine: `42` registers for the embedded `FibonacciHeap`
subroutine plus `38` local registers for graph arrays, parameters, tags, and scratch. -/
abbrev rES : ℕ := 80

/-- Arena space (`13 * n + 6 * mCap + 1` words) for `EvenShiloach` on `WordRAM`:
`9 * n + 1` words for the embedded `FibonacciHeap`, `4 * n` words for vertex arrays
(`dist`, `inHead`, `inCur`, `outHead`), and `6 * mCap` words for edge arrays
(`src`, `dst`, `weight`, `active`, `inNext`, `outNext`). Independent of `capD`. -/
@[expose, wram_arith] def evenShiloachSpace (n mCap : ℕ) : ℕ := 13 * n + 6 * mCap + 1

/-- Potential credit per queued vertex in `EvenShiloach` (`O(log n)`). -/
@[expose] def esQueueCredit (n : ℕ) : ℕ := 420 * (Nat.log 2 (max n 2) + 1) + 120

/-- Potential credit per vertex distance decrement (`O(log n)`). -/
@[expose] def esVertCredit (n : ℕ) : ℕ := esQueueCredit n + 260

/-- Potential credit per outgoing edge per distance decrement (`O(log n)`). -/
@[expose] def esOutCredit (n : ℕ) : ℕ := esQueueCredit n + 260

/-- Potential credit per incoming cursor advance (`O(1)`). -/
@[expose] def esInCredit : ℕ := 32

/-- Per-operation amortized instruction charge for `EvenShiloach`:
* `loadEdge`: constant `40` (`O(1)`),
* `finalize`: one-time `O((n + mCap) · (capD + 1) · (log n + 1))` preprocessing + potential fund,
* `deleteEdge` / `increaseWeight`: `O(log n)` amortized charge,
* `queryDist`: exact constant `12` (`O(1)` worst-case). -/
@[expose] def evenShiloachCharge {n mCap : ℕ} (s : DecrementalSSSPState n mCap) :
    DecrementalSSSPOp n mCap → ℕ
  | .loadEdge _ _ _ _ => 40
  | .finalize =>
      (esVertCredit n * n + (esOutCredit n + 3 * esInCredit) * mCap + 800 * (n + mCap + 1)) *
        (s.capD + 2) + 500 * (Nat.log 2 (max n 2) + 1) * (n + 1) + 500
  | .deleteEdge _ => esQueueCredit n + 260
  | .increaseWeight _ _ => esQueueCredit n + 260
  | .queryDist _ => 12

/-- Standalone register argument encoding for `DecrementalSSSPOp` in `evenShiloachSubroutine`:
3-bit tag in registers `61..63` and operands in `64..67`. -/
@[expose] def evenShiloachEncode {n mCap : ℕ} : DecrementalSSSPOp n mCap → Fin rES → ℕ
  | .queryDist v => fun i => if i = ⟨64, by decide⟩ then v.val else 0
  | .loadEdge eid u v wt => fun i =>
      if i = ⟨63, by decide⟩ then 1 else if i = ⟨64, by decide⟩ then eid.val
      else if i = ⟨65, by decide⟩ then u.val else if i = ⟨66, by decide⟩ then v.val
      else if i = ⟨67, by decide⟩ then wt else 0
  | .finalize => fun i => if i = ⟨62, by decide⟩ then 1 else 0
  | .deleteEdge eid => fun i =>
      if i = ⟨62, by decide⟩ then 1 else if i = ⟨63, by decide⟩ then 1
      else if i = ⟨64, by decide⟩ then eid.val else 0
  | .increaseWeight eid w' => fun i =>
      if i = ⟨61, by decide⟩ then 1 else if i = ⟨64, by decide⟩ then eid.val
      else if i = ⟨65, by decide⟩ then w' else 0

/-- Register argument-matching predicate for inline `evenShiloachSubroutine` calls. -/
@[expose] def evenShiloachArgMatch {n mCap : ℕ} :
    DecrementalSSSPOp n mCap → (Fin rES → ℕ) → Prop
  | .queryDist v => fun regs =>
      regs ⟨61, by decide⟩ = 0 ∧ regs ⟨62, by decide⟩ = 0 ∧ regs ⟨63, by decide⟩ = 0 ∧
      regs ⟨64, by decide⟩ = v.val
  | .loadEdge eid u v wt => fun regs =>
      regs ⟨61, by decide⟩ = 0 ∧ regs ⟨62, by decide⟩ = 0 ∧ regs ⟨63, by decide⟩ ≠ 0 ∧
      regs ⟨64, by decide⟩ = eid.val ∧ regs ⟨65, by decide⟩ = u.val ∧
      regs ⟨66, by decide⟩ = v.val ∧ regs ⟨67, by decide⟩ = wt
  | .finalize => fun regs =>
      regs ⟨61, by decide⟩ = 0 ∧ regs ⟨62, by decide⟩ ≠ 0 ∧ regs ⟨63, by decide⟩ = 0
  | .deleteEdge eid => fun regs =>
      regs ⟨61, by decide⟩ = 0 ∧ regs ⟨62, by decide⟩ ≠ 0 ∧ regs ⟨63, by decide⟩ ≠ 0 ∧
      regs ⟨64, by decide⟩ = eid.val
  | .increaseWeight eid w' => fun regs =>
      regs ⟨61, by decide⟩ ≠ 0 ∧ regs ⟨64, by decide⟩ = eid.val ∧ regs ⟨65, by decide⟩ = w'

/-- Output register decoder for `evenShiloachSubroutine`: `queryDist` reads the raw distance word
from register `68` (`evenShiloachSubroutine.output`); updates return `PUnit.unit`. -/
@[expose] def evenShiloachDecode {n mCap : ℕ} :
    (o : DecrementalSSSPOp n mCap) → (Fin rES → ℕ) → Option o.Result
  | .loadEdge _ _ _ _, _ => some PUnit.unit
  | .finalize, _ => some PUnit.unit
  | .deleteEdge _, _ => some PUnit.unit
  | .increaseWeight _ _, _ => some PUnit.unit
  | .queryDist _, regs => some (regs ⟨68, by decide⟩)

end Cslib.DataStructure.DynamicGraph
