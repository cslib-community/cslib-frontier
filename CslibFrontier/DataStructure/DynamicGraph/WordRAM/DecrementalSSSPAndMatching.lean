/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Subroutine
public import CslibFrontier.DataStructure.WordRAM.StateTransition
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.DataStructure.PriorityQueue.WordRAM.FibonacciHeap
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.WramOmega

/-!
# Deterministic Decremental Bounded-Distance SSSP and Fully Dynamic (3/2)-Matching on WordRAM

This module compiles two deterministic dynamic graph data structures onto `Cslib.WordRAM` over
`Basis.exact` (lifting instruction-for-instruction to `Basis.standard` via
`StateTransitionImpl.toStandard`):

1. **Weighted Decremental Bounded-Distance SSSP (`evenShiloachImpl`):**
   Following Even and Shiloach [EvenShiloach1981], maintains exact truncated shortest-path distances
   `min (dist_G(source, v)) (capD + 1)` on a directed positively-weighted multigraph under
   initial edge loading (`loadEdge`, `finalize`) followed by arbitrary online `deleteEdge`,
   `increaseWeight`, and `queryDist` operations. Incoming and outgoing adjacency lists are stored
   as immutable singly-linked lists with active tombstones, preserving the incoming scan-cursor
   partition `[prefix, suffix)` without swap-to-tail cursor corruption, while orphaned vertices
   are prioritized via the canonical `Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap`
   subroutine (`FibonacciHeap.impl`).
   * `queryDist v`: **worst-case `≤ 12` WordRAM instructions** (`O(1)`), `Modifies ∅`, `ΔΦ = 0`.
   * `deleteEdge` / `increaseWeight`: **`O(log n)` amortized WordRAM instructions** funded by the
     one-time `finalize` preprocessing charge `O((n + mCap) · (capD + 1) · (log n + 1))`.
   * Space: `evenShiloachSpace n mCap = 13 * n + 6 * mCap + 1` words (independent of `capD`).

2. **Fully Dynamic `(3/2)`-Approximate Matching (`neimanSolomonImpl`):**
   Following Neiman and Solomon [NeimanSolomon2016] and Claude Berge's augmenting-path
   characterization [Berge1957], maintains a valid matching `M` with no length-1 or length-3
   augmenting paths (`2 * |M*| ≤ 3 * |M|` for every matching `M*` in `G`) under online
   handle-addressed `insertEdge` and `deleteEdge` updates. Uses bounded free-vertex degree
   (`deg(f) ≤ 2 * Δ`) via pigeonhole surrogate swaps, reciprocal `freeNbrs` doubly-linked lists,
   and `[M_epoch / 2, 2 * M_epoch]` epoch rebuilding scanning the compact `activeEdges` array
   `nsActBase[0 .. nsMCur)` (`nsMCur = |E|`) in `nsShrinkRebuildCode` so rebuild work is bounded by
   `O(|E| + 1)` strictly independent of `n`.
   * `matchedMate u`, `matchingSize`: **worst-case `≤ 10` WordRAM instructions**, `Modifies ∅`.
   * `insertEdge`, `deleteEdge`: **`O(Nat.sqrt |E| + 1)` amortized WordRAM instructions** across
     arbitrary adaptive update histories.

## Main definitions

* `Cslib.DataStructure.DynamicGraph.WeightedArc`, `DecrementalSSSPState`, `DecrementalSSSPOp`,
  `exactTruncatedDist`, `decrementalSSSPSpec`: decremental bounded-distance SSSP specification.
* `Cslib.DataStructure.DynamicGraph.evenShiloachSpace`, `evenShiloachCharge`,
  `evenShiloachSubroutine`, `evenShiloachImpl`: WordRAM Even-Shiloach implementation and
  `StateTransitionImpl` certificate.
* `Cslib.DataStructure.DynamicGraph.UndirectedEdge`, `DynamicMatchingState`,
  `DynamicMatchingOp`, `dynamicMatchingSpec`: fully dynamic `(3/2)`-matching specification.
* `Cslib.DataStructure.DynamicGraph.neimanSolomonSpace`, `neimanSolomonCharge`,
  `neimanSolomonSubroutine`, `neimanSolomonImpl`: WordRAM Neiman-Solomon implementation and
  `StateTransitionImpl` certificate.

## Main results

* `Cslib.DataStructure.DynamicGraph.exactTruncatedDist_eq_of_bellman`: Bellman optimality
  fixed-point uniqueness for exact truncated shortest-path distances.
* `Cslib.DataStructure.DynamicGraph.evenShiloach_queryDist_worstCase`: worst-case `O(1)`
  (`≤ 12` instructions), memory-preserving, zero-potential-change query certificate.
* `Cslib.DataStructure.DynamicGraph.two_mul_opt_le_three_mul_card_of_no_len3_aug`: Berge
  length-5 augmenting-path `(3/2)`-approximation theorem.
* `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchedMate_worstCase`,
  `Cslib.DataStructure.DynamicGraph.neimanSolomon_matchingSize_worstCase`: worst-case `O(1)`
  read-only query certificates for dynamic matching.

## References

* [C. Berge, *Two theorems in graph theory*][Berge1957]
* [E. W. Dijkstra, *A note on two problems in connexion with graphs*][Dijkstra1959]
* [S. Even and Y. Shiloach, *An On-Line Edge-Deletion Problem*][EvenShiloach1981]
* [M. L. Fredman and R. E. Tarjan, *Fibonacci heaps and their uses in improved network
  optimization algorithms*][FredmanTarjan1987]
* [O. Neiman and S. Solomon, *Simple Deterministic Algorithms for Fully Dynamic Maximal
  Matching*][NeimanSolomon2016]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.DataStructure.DynamicGraph

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.WordRAM
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.WordRAM
open scoped Cslib.WordRAM

/-! ## Part 1: Decremental Bounded-Distance Weighted SSSP Specification -/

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
            if h : arc.dst = v ∧ 0 < arc.weight ∧ arc.weight ≤ d + 1 then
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
  cases h with | refl => exact Nat.zero_le _ | step _ _ _ _ _ _ _ hle => exact hle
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
    apply Finset.min'_le; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Or.inr ⟨Nat.zero_le _, by simp [reachWithin]⟩⟩
  omega

/-- Any `WeightedReach s v d` upper-bounds `exactTruncatedDist s v`. -/
theorem exactTruncatedDist_le_of_weightedReach {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {v : Fin n} {d : ℕ} (h : WeightedReach s v d) :
    exactTruncatedDist s v ≤ d := by
  have hd : d ≤ s.capD := weightedReach_le_capD h; apply Finset.min'_le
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
  simp only [exactTruncatedDist] at hle; simp only [Finset.mem_filter, Finset.mem_range] at hmem
  rcases hmem.right with hcap | ⟨hd, hreach⟩
  · exact absurd hcap (by omega)
  · exact (reachWithin_eq_true_iff s _ v hd).mp hreach

/-- **Bellman Optimality Fixed-Point Uniqueness:**
Any distance assignment `dist : Fin n → ℕ` with `dist source = 0`, `dist v ≤ capD + 1`,
the triangle inequality on all active edges, and a tight active incoming parent for every
non-source vertex with `dist v ≤ capD` equals `exactTruncatedDist s` everywhere. -/
theorem exactTruncatedDist_eq_of_bellman {n mCap : ℕ} {s : DecrementalSSSPState n mCap}
    {dist : Fin n → ℕ}
    (hPos : ∀ eid arc, s.edges eid = some arc → 0 < arc.weight)
    (hSrc : dist s.source = 0)
    (hCap : ∀ v, dist v ≤ s.capD + 1)
    (hTri : ∀ eid arc, s.edges eid = some arc → dist arc.dst ≤ dist arc.src + arc.weight)
    (hPar : ∀ v, v ≠ s.source → dist v ≤ s.capD →
      ∃ eid arc, s.edges eid = some arc ∧ arc.dst = v ∧ dist arc.src + arc.weight = dist v) :
    ∀ v, dist v = exactTruncatedDist s v := by
  have hle : ∀ v d, WeightedReach s v d → dist v ≤ d := by
    intro v d hr
    induction hr with
    | refl => rw [hSrc]
    | step eid arc _ hopt hsrc hdst _ _ ih =>
      have ht := hTri eid arc hopt
      rw [hsrc, hdst] at ht
      omega
  have hge : ∀ k v, dist v = k → exactTruncatedDist s v ≤ dist v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hdv
      by_cases hvs : v = s.source
      · subst hvs
        rw [exactTruncatedDist_source]
        omega
      · by_cases hlt : dist v ≤ s.capD
        · obtain ⟨eid, arc, hopt, hdst, htight⟩ := hPar v hvs hlt
          have hw := hPos eid arc hopt
          have hu_lt : dist arc.src < k := by omega
          have hu_le : exactTruncatedDist s arc.src ≤ dist arc.src :=
            ih (dist arc.src) hu_lt arc.src rfl
          have hu_cap : exactTruncatedDist s arc.src ≤ s.capD := by omega
          have hru := weightedReach_exactTruncatedDist hu_cap
          have hrv := WeightedReach.step eid arc hru hopt rfl hdst hw (by omega)
          have := exactTruncatedDist_le_of_weightedReach hrv
          omega
        · have := exactTruncatedDist_le s v
          omega
  intro v
  have h1 : exactTruncatedDist s v ≤ dist v := hge (dist v) v rfl
  have h2 : dist v ≤ exactTruncatedDist s v := by
    by_cases hlt : exactTruncatedDist s v ≤ s.capD
    · exact hle v _ (weightedReach_exactTruncatedDist hlt)
    · have := hCap v
      omega
  omega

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

/-! ### Even-Shiloach WordRAM Register Map, Arena Space, Charges, and Machine Code -/

/-- Register count of the Even-Shiloach machine: `42` registers for the embedded `FibonacciHeap`
subroutine plus `38` local registers for graph arrays, parameters, tags, and scratch. -/
abbrev rES : ℕ := 80
private abbrev fFib : Fin FibonacciHeap.rFib → Fin rES := Fin.castLE (by decide)
private theorem fFib_injective : Function.Injective fFib := Fin.castLE_injective _
private abbrev fibN : Fin rES := fFib FibonacciHeap.nReg
private abbrev fibFrontier : Fin rES := fFib FibonacciHeap.frontierReg
private abbrev fibOutFlag : Fin rES := fFib FibonacciHeap.outFlag
private abbrev fibOutV : Fin rES := fFib FibonacciHeap.outV
private abbrev fibOutK : Fin rES := fFib FibonacciHeap.outK
private abbrev esN : Fin rES := ⟨42, by decide⟩
private abbrev esMCap : Fin rES := ⟨43, by decide⟩
private abbrev esCapD : Fin rES := ⟨44, by decide⟩
private abbrev esSrc : Fin rES := ⟨45, by decide⟩
private abbrev esBase : Fin rES := ⟨46, by decide⟩
private abbrev esFrontier : Fin rES := ⟨47, by decide⟩
private abbrev esZeroP : Fin rES := ⟨48, by decide⟩
private abbrev esOneP : Fin rES := ⟨49, by decide⟩
private abbrev esDistBase : Fin rES := ⟨50, by decide⟩
private abbrev esInHeadBase : Fin rES := ⟨51, by decide⟩
private abbrev esInCurBase : Fin rES := ⟨52, by decide⟩
private abbrev esOutHeadBase : Fin rES := ⟨53, by decide⟩
private abbrev esSrcBase : Fin rES := ⟨54, by decide⟩
private abbrev esDstBase : Fin rES := ⟨55, by decide⟩
private abbrev esWtBase : Fin rES := ⟨56, by decide⟩
private abbrev esActBase : Fin rES := ⟨57, by decide⟩
private abbrev esInNextBase : Fin rES := ⟨58, by decide⟩
private abbrev esOutNextBase : Fin rES := ⟨59, by decide⟩
private abbrev esLocked : Fin rES := ⟨60, by decide⟩
private abbrev esTag2 : Fin rES := ⟨61, by decide⟩
private abbrev esTag1 : Fin rES := ⟨62, by decide⟩
private abbrev esTag0 : Fin rES := ⟨63, by decide⟩
private abbrev esArg0 : Fin rES := ⟨64, by decide⟩
private abbrev esArg1 : Fin rES := ⟨65, by decide⟩
private abbrev esArg2 : Fin rES := ⟨66, by decide⟩
private abbrev esArg3 : Fin rES := ⟨67, by decide⟩
private abbrev esOut : Fin rES := ⟨68, by decide⟩
private abbrev esCur : Fin rES := ⟨69, by decide⟩
private abbrev esZ : Fin rES := ⟨70, by decide⟩
private abbrev esO : Fin rES := ⟨71, by decide⟩
private abbrev esT0 : Fin rES := ⟨72, by decide⟩
private abbrev esT1 : Fin rES := ⟨73, by decide⟩
private abbrev esT2 : Fin rES := ⟨74, by decide⟩
private abbrev esT3 : Fin rES := ⟨75, by decide⟩
private abbrev esT4 : Fin rES := ⟨76, by decide⟩
private abbrev esT5 : Fin rES := ⟨77, by decide⟩
private abbrev esT6 : Fin rES := ⟨78, by decide⟩
private abbrev esT7 : Fin rES := ⟨79, by decide⟩
private def esInputReg (i : Fin rES) : Bool := decide ((17 ≤ i.val ∧ i.val < 42) ∨ 61 ≤ i.val)
private theorem esSet_regs_of_gt {x : Data rES} {r i : Fin rES} {v : ℕ}
    (hr : 61 ≤ r.val) (hi : esInputReg i = false) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (fun h => by subst h; simp [esInputReg] at hi; omega) _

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
private def esAllocSpan : Code .exact rES := ram_exact[ esBase ← esFrontier;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esN;
    esFrontier ← esFrontier + esN; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esFrontier ← esFrontier + esMCap;
    esFrontier ← esFrontier + esMCap; esT0 ← #1; esFrontier ← esFrontier + esT0 ]
private def esInitSetup : Code .exact rES := ram_exact[ esZeroP ← #0; esOneP ← #1; esLocked ← #0;
    fibN ← esN; fibFrontier ← esBase; ⟪FibonacciHeap.code.toSubroutineCode.initFresh.rename fFib⟫;
    esDistBase ← fibFrontier; esInHeadBase ← esDistBase + esN; esInCurBase ← esInHeadBase + esN;
    esOutHeadBase ← esInCurBase + esN; esSrcBase ← esOutHeadBase + esN;
    esDstBase ← esSrcBase + esMCap; esWtBase ← esDstBase + esMCap; esActBase ← esWtBase + esMCap;
    esInNextBase ← esActBase + esMCap; esOutNextBase ← esInNextBase + esMCap ]

/-- `queryDist v`: read `dist[v]` directly into `esOut` (2 instructions inside body, `Modifies ∅`).
-/
private def esQueryDistCode : Code .exact rES :=
  ram_exact[ esT0 ← esDistBase + esArg0; esOut ← *esT0 ]

/-- `loadEdge eid src dst wt`: write edge fields and prepend `eid` to `inAdj[dst]` and
`outAdj[src]` in `O(1)` instructions. -/
private def esLoadEdgeCode : Code .exact rES := ram_exact[ esT0 ← esSrcBase + esArg0;
    *esT0 ← esArg1; esT0 ← esDstBase + esArg0; *esT0 ← esArg2; esT0 ← esWtBase + esArg0;
    *esT0 ← esArg3; esT0 ← esActBase + esArg0; *esT0 ← esOneP; esT1 ← esArg0 + esOneP;
    esT0 ← esInHeadBase + esArg2; esT2 ← *esT0; *esT0 ← esT1; esT0 ← esInNextBase + esArg0;
    *esT0 ← esT2; esT0 ← esOutHeadBase + esArg1; esT2 ← *esT0; *esT0 ← esT1;
    esT0 ← esOutNextBase + esArg0; *esT0 ← esT2 ]
private def esScanBody : Code .exact rES := ram_exact[ esT4 ← esT3 - esOneP;
    esT1 ← esActBase + esT4; esT5 ← *esT1; if esT5 = esZeroP then [ esT1 ← esInNextBase + esT4;
    esT3 ← *esT1; esT1 ← esInCurBase + esT0; *esT1 ← esT3;
    if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ] ] else [ esT1 ← esSrcBase +
    esT4; esT5 ← *esT1; esT1 ← esDistBase + esT5; esT5 ← *esT1; esT1 ← esWtBase + esT4;
    esT6 ← *esT1; esT5 ← esT5 + esT6; if esT2 < esT5 then [ esT1 ← esInNextBase + esT4;
    esT3 ← *esT1; esT1 ← esInCurBase + esT0; *esT1 ← esT3;
    if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ] ] else [ esT7 ← esZeroP ] ] ]

/-- Inner scan loop of Even-Shiloach for vertex `esT0` at distance `esT2 = dist[esT0]`. -/
private def esScanInCurCode : Code .exact rES := ram_exact[ esT1 ← esInCurBase + esT0;
    esT3 ← *esT1; if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ];
    while esZeroP < esT7 do [ ⟪esScanBody⟫ ] ]

/-- Outgoing notification step for vertex `esT0` whose distance was just incremented by `1`. -/
private def esNotifyBody : Code .exact rES := ram_exact[ esT4 ← esT3 - esOneP;
    esT1 ← esActBase + esT4; esT5 ← *esT1; if esZeroP < esT5 then [ esT1 ← esDstBase + esT4;
    esT5 ← *esT1; if esT5 = esT0 then [ esT1 ← esZeroP ] else [ esT1 ← esInCurBase + esT5;
    esT6 ← *esT1; if esT6 = esT3 then [ esT1 ← esInNextBase + esT4; esT6 ← *esT1;
    esT1 ← esInCurBase + esT5; *esT1 ← esT6;
    if esT5 = esSrc then [ esT1 ← esZeroP ] else [ esT1 ← esDistBase + esT5; esT6 ← *esT1;
    esT7 ← esCapD + esOneP;
    if esT6 < esT7 then [ ⟪FibonacciHeap.code.callGetKey fFib esZeroP esOneP esT5⟫;
    esT7 ← fibOutFlag;
    if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ] else
    [ esT1 ← esZeroP ] ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ←
    esZeroP ]; esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]
private def esNotifyOutCode : Code .exact rES :=
  ram_exact[ esT1 ← esOutHeadBase + esT0; esT3 ← *esT1; while esZeroP < esT3 do [ ⟪esNotifyBody⟫ ] ]
private def esRepairInc : Code .exact rES := ram_exact[ esT2 ← esT2 + esOneP;
    esT1 ← esDistBase + esT0; *esT1 ← esT2; esT1 ← esInHeadBase + esT0; esT3 ← *esT1;
    esT1 ← esInCurBase + esT0; *esT1 ← esT3; esT7 ← esCapD + esOneP ]
private def esRepairBranch : Code .exact rES := ram_exact[ if esT3 = esZeroP then [ ⟪esRepairInc⟫;
    if esT2 < esT7 then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2⟫ ] else [
    esT1 ← esZeroP ]; ⟪esNotifyOutCode⟫ ] else [ esT1 ← esZeroP ] ]
private def esRepairBody : Code .exact rES := ram_exact[ ⟪FibonacciHeap.code.callExtractMin fFib
    esOneP⟫; esT0 ← fibOutV; esT2 ← fibOutK; ⟪esScanInCurCode⟫; ⟪esRepairBranch⟫;
    ⟪FibonacciHeap.code.callIsEmpty fFib esZeroP⟫; esT7 ← fibOutFlag ]

/-- Main Even-Shiloach orphan-repair loop draining the embedded `FibonacciHeap`. -/
private def esRepairLoopCode : Code .exact rES := ram_exact[ ⟪FibonacciHeap.code.callIsEmpty fFib
    esZeroP⟫; esT7 ← fibOutFlag; while esT7 = esZeroP do [ ⟪esRepairBody⟫ ] ]

/-- Shared post-modification orphan check for `deleteEdge` and `increaseWeight`. -/
private def esMaybeRepairCode : Code .exact rES := ram_exact[ esT1 ← esDstBase + esArg0;
    esT0 ← *esT1; esT1 ← esInCurBase + esT0; esT2 ← *esT1; esT3 ← esArg0 + esOneP;
    if esT2 = esT3 then [ esT1 ← esInNextBase + esArg0; esT2 ← *esT1; esT1 ← esInCurBase + esT0;
    *esT1 ← esT2; if esT0 = esSrc then [ esT1 ← esZeroP ] else [ esT1 ← esDistBase + esT0;
    esT2 ← *esT1; esT3 ← esCapD + esOneP;
    if esT2 < esT3 then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2⟫;
    ⟪esRepairLoopCode⟫ ] else [ esT1 ← esZeroP ] ] ] else [ esT1 ← esZeroP ] ]
private def esDeleteEdgeCode : Code .exact rES :=
  ram_exact[ esT1 ← esActBase + esArg0; *esT1 ← esZeroP; ⟪esMaybeRepairCode⟫ ]
private def esIncreaseWeightCode : Code .exact rES :=
  ram_exact[ esT1 ← esWtBase + esArg0; *esT1 ← esArg1; ⟪esMaybeRepairCode⟫ ]
private def esFinInitBody : Code .exact rES := ram_exact[
    esT1 ← esDistBase + esT0; *esT1 ← esT2; esT1 ← esInHeadBase + esT0; esT3 ← *esT1;
    esT1 ← esInCurBase + esT0; *esT1 ← esT3; esT0 ← esT0 + esOneP ]
private def esFinInitLoop : Code .exact rES :=
  ram_exact[ esT2 ← esCapD + esOneP; esT0 ← esZeroP; while esT0 < esN do [ ⟪esFinInitBody⟫ ] ]
private def esFinRelaxBody : Code .exact rES := ram_exact[ esT1 ← esActBase + esT2; esT3 ← *esT1;
    if esZeroP < esT3 then [ esT1 ← esSrcBase + esT2; esT3 ← *esT1; esT1 ← esDistBase + esT3;
    esT3 ← *esT1; esT1 ← esWtBase + esT2; esT4 ← *esT1; esT3 ← esT3 + esT4;
    esT1 ← esDstBase + esT2; esT4 ← *esT1; esT1 ← esDistBase + esT4; esT5 ← *esT1;
    if esT3 < esT5 then [ *esT1 ← esT3 ] else [ esT1 ← esZeroP ] ] else [ esT1 ← esZeroP ];
    esT2 ← esT2 + esOneP ]
private def esFinRelaxRound : Code .exact rES :=
  ram_exact[ esT2 ← esZeroP; while esT2 < esMCap do [ ⟪esFinRelaxBody⟫ ] ]
private def esFinAlignBody : Code .exact rES := ram_exact[ if esT0 = esSrc then [ esT1 ← esZeroP ]
    else [ esT1 ← esDistBase + esT0; esT2 ← *esT1; esT3 ← esCapD + esOneP;
    if esT2 < esT3 then [ ⟪esScanInCurCode⟫ ] else [ esT1 ← esZeroP ] ]; esT0 ← esT0 + esOneP ]
private def esFinAlignLoop : Code .exact rES :=
  ram_exact[ esT0 ← esZeroP; while esT0 < esN do [ ⟪esFinAlignBody⟫ ] ]
private def esFinalizeCode : Code .exact rES := ram_exact[
    ⟪esFinInitLoop⟫; esT1 ← esDistBase + esSrc; *esT1 ← esZeroP; esT0 ← esZeroP;
    while esT0 < esCapD do [ ⟪esFinRelaxRound⟫; esT0 ← esT0 + esOneP ];
    ⟪esFinAlignLoop⟫; esLocked ← esOneP ]

/-- Unified 3-bit-tag dispatcher for `DecrementalSSSPOp`: `(0,0,0)` = `queryDist`,
`(0,0,1)` = `loadEdge`, `(0,1,0)` = `finalize`, `(0,1,1)` = `deleteEdge`,
`(1,0,0)` = `increaseWeight`. -/
private def esDispatchCode : Code .exact rES := ram_exact[ if esTag2 = esZeroP then [ if esTag1 =
    esZeroP then [ if esTag0 = esZeroP then [ ⟪esQueryDistCode⟫ ] else [ ⟪esLoadEdgeCode⟫ ] ] else
    [ if esTag0 = esZeroP then [ ⟪esFinalizeCode⟫ ] else [ ⟪esDeleteEdgeCode⟫ ] ] ] else [
    ⟪esIncreaseWeightCode⟫ ] ]

/-- Uniform `SubroutineCode .exact rES 4` bundle for Even-Shiloach decremental bounded-distance
weighted SSSP, reusing canonical `FibonacciHeap.code` for orphan prioritization. -/
def evenShiloachSubroutine : SubroutineCode .exact rES 4 where
  allocSpan := esAllocSpan
  initSetup := esInitSetup
  code := esDispatchCode
  frontierReg := esFrontier
  baseReg := esBase
  initParams := ![esN, esMCap, esCapD, esSrc]
  curReg := esCur
  zeroReg := esZ
  oneReg := esO
  incCur := .exactBin .add esCur esCur esO
  input := esInputReg
  output := esOut

/-- Frontier register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_frontierReg :
    evenShiloachSubroutine.frontierReg = ⟨47, by decide⟩ := by rfl

/-- Initialization parameter registers `![n, mCap, capD, source]` of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_initParams :
    evenShiloachSubroutine.initParams =
      ![⟨42, by decide⟩, ⟨43, by decide⟩, ⟨44, by decide⟩, ⟨45, by decide⟩] := by rfl

/-- Persistent base-address register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_baseReg :
    evenShiloachSubroutine.baseReg = ⟨46, by decide⟩ := by rfl

/-- Input/scratch register mask of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_input (i : Fin rES) :
    evenShiloachSubroutine.input i = decide ((17 ≤ i.val ∧ i.val < 42) ∨ 61 ≤ i.val) := by rfl

/-- Primary output register of `evenShiloachSubroutine`. -/
@[simp] theorem evenShiloachSubroutine_output :
    evenShiloachSubroutine.output = ⟨68, by decide⟩ := by rfl

/-! ### Even-Shiloach Concrete State, Singly-Linked Lists, Invariant, and Potential -/

/-- Acyclic singly-linked list of edge handles in `Fin mCap` encoded by `next` (`0` = nil,
`e.val + 1` = handle `e`). -/
private inductive IndList {mCap : ℕ} (next : Fin mCap → ℕ) : ℕ → List (Fin mCap) → Prop where
  | nil : IndList next 0 []
  | cons {e : Fin mCap} {L : List (Fin mCap)} :
      e ∉ L → IndList next (next e) L → IndList next (e.val + 1) (e :: L)
private def walkList {mCap : ℕ} (next : Fin mCap → ℕ) : ℕ → ℕ → List (Fin mCap)
  | 0, _ => []
  | fuel + 1, cur =>
      if h : 0 < cur ∧ cur - 1 < mCap then
        let e : Fin mCap := ⟨cur - 1, h.right⟩
        e :: walkList next fuel (next e)
      else []
private theorem IndList.nodup {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ} {L : List (Fin mCap)}
    (hl : IndList next h L) : L.Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | cons hne _ ih => exact List.nodup_cons.mpr ⟨hne, ih⟩
private theorem IndList.length_le {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ} {L : List (Fin mCap)}
    (hl : IndList next h L) : L.length ≤ mCap := by
  have hcard : L.toFinset.card ≤ Fintype.card (Fin mCap) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hl.nodup, Fintype.card_fin] at hcard; exact hcard
private theorem IndList.walkList_eq {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ} {L : List (Fin mCap)}
    (hl : IndList next h L) : ∀ fuel, L.length ≤ fuel → walkList next fuel h = L := by
  induction hl with
  | nil => intro fuel _; cases fuel <;> simp [walkList]
  | @cons e L' _ _ ih =>
    intro fuel hlen; cases fuel with
    | zero => simp at hlen
    | succ fuel' =>
      simp only [walkList]
      have hcond : 0 < e.val + 1 ∧ e.val + 1 - 1 < mCap := ⟨by omega, by simp⟩
      rw [dite_eq_left hcond]; have he : (⟨e.val + 1 - 1, hcond.right⟩ : Fin mCap) = e :=
        Fin.ext (Nat.add_sub_cancel e.val 1)
      rw [he, ih fuel' (by simp at hlen; omega)]
private theorem IndList.walkList_mCap {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ}
    {L : List (Fin mCap)} (hl : IndList next h L) : walkList next mCap h = L :=
  hl.walkList_eq mCap hl.length_le
private theorem IndList.congr_next {mCap : ℕ} {next₁ next₂ : Fin mCap → ℕ} {h : ℕ}
    {L : List (Fin mCap)} (hl : IndList next₁ h L)
    (heq : ∀ e ∈ L, next₂ e = next₁ e) : IndList next₂ h L := by
  induction hl with
  | nil => exact .nil
  | @cons e L' hne _ ih =>
    refine .cons hne ?_
    rw [heq e (List.mem_cons_self ..)]; exact ih fun e' he' => heq e' (List.mem_cons_of_mem e he')
private theorem IndList.prepend {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ} {L : List (Fin mCap)}
    {e : Fin mCap} (hl : IndList next h L) (hne : e ∉ L) :
    IndList (Function.update next e h) (e.val + 1) (e :: L) := by
  refine .cons hne ?_
  rw [Function.update_self]; exact hl.congr_next fun e' he' =>
    Function.update_of_ne (fun h' : e' = e => hne (h' ▸ he')) h next
private theorem IndList.cons_inv {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ}
    {e : Fin mCap} {rest : List (Fin mCap)} (hl : IndList next h (e :: rest)) :
    h = e.val + 1 ∧ e ∉ rest ∧ IndList next (next e) rest := by
  generalize hh : h = h' at hl
  cases hl with | cons hne hr => exact ⟨rfl, hne, hr⟩
private theorem IndList.cons_of_head_eq_succ {mCap : ℕ} {next : Fin mCap → ℕ} {h : ℕ}
    {e : Fin mCap} {L : List (Fin mCap)} (hl : IndList next h L) (heq : h = e.val + 1) :
    ∃ rest, L = e :: rest ∧ IndList next (next e) rest := by
  rw [heq] at hl; generalize hev : e.val + 1 = ev at hl
  cases hl with
  | nil => omega
  | @cons e2 r _ hr =>
    have : e2 = e := Fin.ext (by omega); subst this; exact ⟨r, rfl, hr⟩
private def esDistOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (9 * n + 1) + v.val)
private def esInHeadOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (10 * n + 1) + v.val)
private def esInCurOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (11 * n + 1) + v.val)
private def esOutHeadOf (n base : ℕ) (x : Data rES) (v : Fin n) : ℕ :=
  x.mem (base + (12 * n + 1) + v.val)
private def esSrcOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + e.val)
private def esDstOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + mCap + e.val)
private def esWtOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 2 * mCap + e.val)
private def esActOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 3 * mCap + e.val)
private def esInNextOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 4 * mCap + e.val)
private def esOutNextOf (n mCap base : ℕ) (x : Data rES) (e : Fin mCap) : ℕ :=
  x.mem (base + (13 * n + 1) + 5 * mCap + e.val)
private def evenShiloachPotential (n mCap capD base : ℕ) (x : Data rES) : ℕ :=
  if x.regs esLocked = 0 then 0
  else
    let qPot := (x.comap fFib).regs FibonacciHeap.szReg
    let vertPot := ∑ v : Fin n, (capD + 1 - esDistOf n base x v); let outPot := ∑ v : Fin n,
      (walkList (esOutNextOf n mCap base x) mCap (esOutHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v)
    let inPot := ∑ v : Fin n,
      (2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
       (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)
    FibonacciHeap.potential (x.comap fFib) + esQueueCredit n * qPot +
      esVertCredit n * vertPot + esOutCredit n * outPot + esInCredit * inPot

/-- Persistent register invariant for `EvenShiloach` registers `42..59`. -/
private structure ESBaseRegs (n mCap capD : ℕ) (source : Fin n) (base : ℕ) (x : Data rES) :
    Prop where
  regs_n : x.regs esN = n
  regs_mCap : x.regs esMCap = mCap
  regs_capD : x.regs esCapD = capD
  regs_src : x.regs esSrc = source.val
  regs_base : x.regs esBase = base
  regs_frontier : x.regs esFrontier = base + evenShiloachSpace n mCap
  regs_zeroP : x.regs esZeroP = 0
  regs_oneP : x.regs esOneP = 1
  regs_distBase : x.regs esDistBase = base + (9 * n + 1)
  regs_inHeadBase : x.regs esInHeadBase = base + (10 * n + 1)
  regs_inCurBase : x.regs esInCurBase = base + (11 * n + 1)
  regs_outHeadBase : x.regs esOutHeadBase = base + (12 * n + 1)
  regs_srcBase : x.regs esSrcBase = base + (13 * n + 1)
  regs_dstBase : x.regs esDstBase = base + (13 * n + 1) + mCap
  regs_wtBase : x.regs esWtBase = base + (13 * n + 1) + 2 * mCap
  regs_actBase : x.regs esActBase = base + (13 * n + 1) + 3 * mCap
  regs_inNextBase : x.regs esInNextBase = base + (13 * n + 1) + 4 * mCap
  regs_outNextBase : x.regs esOutNextBase = base + (13 * n + 1) + 5 * mCap

/-- Static graph/list structure shared between building, finalizing, and decremental phases:
every loaded handle `e` (active or tombstoned) belongs to exactly one `inList (dst e)` and
one `outList (src e)`, with valid endpoints and positive weights `≤ WMax`. -/
private structure ESGraphInv (n mCap WMax base : ℕ) (s : DecrementalSSSPState n mCap)
    (loaded : Finset (Fin mCap)) (inLists outLists : Fin n → List (Fin mCap))
    (x : Data rES) : Prop where
  in_ind : ∀ v : Fin n, IndList (esInNextOf n mCap base x) (esInHeadOf n base x v) (inLists v)
  out_ind : ∀ v : Fin n, IndList (esOutNextOf n mCap base x) (esOutHeadOf n base x v) (outLists v)
  in_mem : ∀ (v : Fin n) (e : Fin mCap),
    e ∈ inLists v ↔ e ∈ loaded ∧ esDstOf n mCap base x e = v.val
  out_mem : ∀ (v : Fin n) (e : Fin mCap),
    e ∈ outLists v ↔ e ∈ loaded ∧ esSrcOf n mCap base x e = v.val
  loaded_bounds : ∀ e ∈ loaded, esSrcOf n mCap base x e < n ∧ esDstOf n mCap base x e < n ∧
    0 < esWtOf n mCap base x e ∧ esWtOf n mCap base x e ≤ WMax
  edges_match : ∀ e : Fin mCap,
    match s.edges e with
    | some arc =>
        e ∈ loaded ∧ esActOf n mCap base x e = 1 ∧ esSrcOf n mCap base x e = arc.src.val ∧
        esDstOf n mCap base x e = arc.dst.val ∧ esWtOf n mCap base x e = arc.weight
    | none => esActOf n mCap base x e = 0

/-- Active orphan-repair invariant (also holds at quiescence with `qState = empty`,
  `locked = true`):
all distances are bounded by `capD + 1`, `dist[source] = 0`, triangle inequality holds everywhere,
every incoming cursor splits `inLists v = pre ++ suf` where `pre` contains only tombstones or
strictly non-tight edges, and every non-source vertex `v ∉ dom qState` with `dist v ≤ capD` has a
tight active incoming parent right at the head of `suf`. -/
private structure ESRepairInv (n mCap capD base : ℕ) (s : DecrementalSSSPState n mCap)
    (inLists : Fin n → List (Fin mCap)) (qState : IndexedMinPQ.State n) (x : Data rES) : Prop where
  dist_source : esDistOf n base x s.source = 0
  dist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1
  tri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
    esDistOf n base x arc.dst ≤ esDistOf n base x arc.src + arc.weight
  q_spec : ∀ v : Fin n, ∀ k : ℕ, qState v = some k →
    v ≠ s.source ∧ k = esDistOf n base x v ∧ k ≤ capD
  cur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap), inLists v = pre ++ suf ∧
    IndList (esInNextOf n mCap base x) (esInCurOf n base x v) suf ∧
    (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x v < esDistOf n base x arc.src + arc.weight) ∧
    (v ≠ s.source → qState v = none → esDistOf n base x v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
        esDistOf n base x arc.src + arc.weight = esDistOf n base x v)

/-- Full quiescent representation invariant for `EvenShiloach` at `(n, mCap, capD, WMax, w,
  base)`. -/
private def ESInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (x : Data rES) : Prop :=
  x.Bounded w ∧ s.source = source ∧ s.capD = capD ∧ ESBaseRegs n mCap capD source base x ∧
  FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib) ∧
  (x.regs esLocked = if s.locked then 1 else 0) ∧
  ∃ (loaded : Finset (Fin mCap)) (inLists outLists : Fin n → List (Fin mCap)),
    ESGraphInv n mCap WMax base s loaded inLists outLists x ∧ (s.locked = false →
      (∀ e ∈ loaded, (s.edges e).isSome) ∧ FibonacciHeap.potential (x.comap fFib) = 0) ∧
    (s.locked = true → ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)

/-- At quiescence (`locked = true`, empty priority queue), `ESRepairInv` implies exact truncated
distances `esDistOf n base x v = exactTruncatedDist s v` for every vertex `v`. -/
private theorem esRepairInv_dist_eq_exact {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES} (hD : s.capD = capD)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x) :
    ∀ v : Fin n, esDistOf n base x v = exactTruncatedDist s v := by
  apply exactTruncatedDist_eq_of_bellman
  · intro eid arc hopt
    have hm := hG.edges_match eid
    rw [hopt] at hm
    obtain ⟨hmem, _, _, _, hwt⟩ := hm
    have hb := hG.loaded_bounds eid hmem
    omega
  · exact hR.dist_source
  · intro v
    rw [hD]
    exact hR.dist_le v
  · exact hR.tri
  · intro v hvs hle
    obtain ⟨pre, suf, hsplit, _, _, hpar⟩ := hR.cur_split v
    obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs rfl (by omega)
    have hmem_in : e ∈ inLists v := by
      rw [hsplit, hsuf]
      simp
    have hdst_eq : esDstOf n mCap base x e = v.val := ((hG.in_mem v e).mp hmem_in).right
    have hm := hG.edges_match e
    rw [hopt] at hm
    exact ⟨e, arc, hopt, Fin.ext (by omega), htight⟩
private theorem sum_lists_length_le {n mCap : ℕ} {loaded : Finset (Fin mCap)}
    {lists : Fin n → List (Fin mCap)} {key : Fin mCap → ℕ} (hnodup : ∀ v, (lists v).Nodup)
    (hmem : ∀ v e, e ∈ lists v ↔ e ∈ loaded ∧ key e = v.val) :
    (∑ v : Fin n, (lists v).length) ≤ mCap := by
  have hcard : ∀ v : Fin n, (lists v).length = (loaded.filter fun e => key e = v.val).card :=
    fun v => by
      rw [← List.toFinset_card_of_nodup (hnodup v)]; congr 1; ext e
      simp only [List.mem_toFinset, Finset.mem_filter, hmem v e]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun v : Fin n => loaded.filter fun e => key e = v.val) := fun u _ v _ huv => by
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro e hu hv; exact huv (Fin.ext (hu.right.symm.trans hv.right))
  rw [← Finset.card_biUnion hdisj]; exact (Finset.card_le_card fun e he => by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at he
    exact he.choose_spec.left).trans (by simpa using Finset.card_le_univ loaded)
private theorem sum_inLists_length_le {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    (∑ v : Fin n, (inLists v).length) ≤ mCap :=
  sum_lists_length_le (fun v => (hG.in_ind v).nodup) hG.in_mem
private theorem sum_outLists_length_le {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    (∑ v : Fin n, (outLists v).length) ≤ mCap :=
  sum_lists_length_le (fun v => (hG.out_ind v).nodup) hG.out_mem

/-! ### Even-Shiloach Framing, Calling Convention, Initialization, `queryDist`, and `loadEdge` -/
private theorem esOwns_fib {n mCap base a : ℕ}
    (ha : a ∈ (Block.mk base (FibonacciHeap.space n)).footprint) :
    a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint := by
  simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space, evenShiloachSpace] at ha ⊢
  omega
private theorem esModifies_fib {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk base (FibonacciHeap.space n)).footprint m₁ m₂) :
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint m₁ m₂ :=
  fun a ha => h a (fun hf => ha (esOwns_fib hf))
private theorem esModifies_trans {base space : ℕ} {m₁ m₂ m₃ : ℕ → ℕ}
    (h₁ : Modifies (Block.mk base space).footprint m₁ m₂)
    (h₂ : Modifies (Block.mk base space).footprint m₂ m₃) :
    Modifies (Block.mk base space).footprint m₁ m₃ := by
  simpa only [Finset.union_self] using h₁.trans h₂
private theorem esMem_eq_of_fib {n base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : Modifies (Block.mk base (FibonacciHeap.space n)).footprint m₁ m₂)
    {a : ℕ} (ha : base + (9 * n + 1) ≤ a) : m₂ a = m₁ a :=
  h a (by simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space]; omega)
private theorem memSlice_eq {r k off : ℕ} {x y : Data r}
    (h : ∀ a, off ≤ a → a < off + k → y.mem a = x.mem a) :
    (fun i : Fin k => y.mem (off + i.val)) = (fun i : Fin k => x.mem (off + i.val)) :=
  funext fun i => h (off + i.val) (by omega) (by have := i.isLt; omega)
private theorem esGraph_of_views {n mCap WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (h1 : esInHeadOf n base y = esInHeadOf n base x)
    (h2 : esOutHeadOf n base y = esOutHeadOf n base x)
    (h3 : esSrcOf n mCap base y = esSrcOf n mCap base x)
    (h4 : esDstOf n mCap base y = esDstOf n mCap base x)
    (h7 : esInNextOf n mCap base y = esInNextOf n mCap base x)
    (h8 : esOutNextOf n mCap base y = esOutNextOf n mCap base x)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hB : ∀ e ∈ loaded, esSrcOf n mCap base y e < n ∧ esDstOf n mCap base y e < n ∧
      0 < esWtOf n mCap base y e ∧ esWtOf n mCap base y e ≤ WMax)
    (hE : ∀ e : Fin mCap, match s'.edges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base y e = 1 ∧
        esSrcOf n mCap base y e = arc.src.val ∧ esDstOf n mCap base y e = arc.dst.val ∧
        esWtOf n mCap base y e = arc.weight
      | none => esActOf n mCap base y e = 0) :
    ESGraphInv n mCap WMax base s' loaded inLists outLists y :=
  ⟨fun v => h7 ▸ h1 ▸ hG.in_ind v, fun v => h8 ▸ h2 ▸ hG.out_ind v,
   fun v e => h4 ▸ hG.in_mem v e, fun v e => h3 ▸ hG.out_mem v e, hB, hE⟩
private theorem esGraph_of_mem_eq {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (10 * n + 1) ≤ a →
      (a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a) →
      a < base + evenShiloachSpace n mCap → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y := by
  have hm (a : ℕ) (h1 : base + (10 * n + 1) ≤ a)
      (h2 : a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a)
      (h3 : a < base + (13 * n + 1) + 6 * mCap) : y.mem a = x.mem a :=
    hmem a h1 h2 (by unfold evenShiloachSpace; omega)
  have h1 : esInHeadOf n base y = esInHeadOf n base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inl (by omega)) (by omega)
  have h2 : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h3 : esSrcOf n mCap base y = esSrcOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h4 : esDstOf n mCap base y = esDstOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h5 : esWtOf n mCap base y = esWtOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h6 : esActOf n mCap base y = esActOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h7 : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  have h8 : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a ha1 ha2 => hm a (by omega) (Or.inr (by omega)) (by omega)
  exact esGraph_of_views h1 h2 h3 h4 h7 h8 hG
    (fun e he => by
      rw [h3, h4, h5]
      exact hG.loaded_bounds e he)
    (fun e => by
      rw [h6, h3, h4, h5]
      exact hG.edges_match e)
private theorem esGraph_of_fib {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y :=
  esGraph_of_mem_eq (fun a h1 _ _ => hmem a (by omega)) hG
private theorem esRepairInv_of_mem_eq {n mCap capD base : ℕ} {s : DecrementalSSSPState n mCap}
    {inLists : Fin n → List (Fin mCap)} {qS : IndexedMinPQ.State n} {x y : Data rES}
    (hmem : ∀ a, ((base + (9 * n + 1) ≤ a ∧ a < base + (10 * n + 1)) ∨
      (base + (11 * n + 1) ≤ a ∧ a < base + (12 * n + 1)) ∨
      (base + (13 * n + 1) + 4 * mCap ≤ a ∧ a < base + (13 * n + 1) + 5 * mCap)) →
      y.mem a = x.mem a)
    (hR : ESRepairInv n mCap capD base s inLists qS x) :
    ESRepairInv n mCap capD base s inLists qS y := by
  have hd : esDistOf n base y = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨h1, by omega⟩)
  have hc : esInCurOf n base y = esInCurOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr (Or.inl ⟨h1, by omega⟩))
  have hn : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr (Or.inr ⟨h1, by omega⟩))
  refine ⟨hd ▸ hR.dist_source, fun v => hd ▸ hR.dist_le v, fun e arc h => hd ▸ hR.tri e arc h,
    fun v k h => hd ▸ hR.q_spec v k h, fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR.cur_split v
  refine ⟨pre, suf, hsp, hn ▸ hc ▸ hind, fun e he arc h => hd ▸ hpre e he arc h, fun h1 h2 h3 => ?_⟩
  rw [hd] at h3 ⊢
  exact hpar h1 h2 h3
private theorem esPot_of_mem_eq {n mCap capD base : ℕ} {x y : Data rES}
    (hl : y.regs esLocked = x.regs esLocked)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
      y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, ((base + (9 * n + 1) ≤ a ∧ a < base + (13 * n + 1)) ∨
      (base + (13 * n + 1) + 4 * mCap ≤ a ∧ a < base + (13 * n + 1) + 6 * mCap)) →
      y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y = evenShiloachPotential n mCap capD base x := by
  have h1 : esDistOf n base y = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h2 : esInHeadOf n base y = esInHeadOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h3 : esInCurOf n base y = esInCurOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h4 : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inl ⟨by omega, by omega⟩)
  have h5 : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr ⟨by omega, by omega⟩)
  have h6 : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hmem a (Or.inr ⟨by omega, by omega⟩)
  have hsz : (y.comap fFib).regs FibonacciHeap.szReg = (x.comap fFib).regs FibonacciHeap.szReg :=
    hfr FibonacciHeap.szReg (by decide)
  have hpf := FibonacciHeap.potential_supported (x := x.comap fFib) (x' := y.comap fFib) hfr
  simp only [evenShiloachPotential, hl, hsz, hpf, h1, h2, h3, h4, h5, h6]
private theorem esFibReg_of_inputReg {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i) :
    ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
      x'.regs (fFib j) = x.regs (fFib j) := fun j hj => by
  simp only [FibonacciHeap.inputReg, decide_eq_false_iff_not, not_le] at hj
  exact hreg (fFib j)
    (by simp only [esInputReg, decide_eq_false_iff_not, fFib, Fin.val_castLE]; omega)
private theorem esBaseRegs_of_eq {n mCap capD : ℕ} {source : Fin n} {base : ℕ}
    {x y : Data rES} (h : ESBaseRegs n mCap capD source base x)
    (hreg : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i) :
    ESBaseRegs n mCap capD source base y where
  regs_n := (hreg esN (by decide) (by decide)).trans h.regs_n
  regs_mCap := (hreg esMCap (by decide) (by decide)).trans h.regs_mCap
  regs_capD := (hreg esCapD (by decide) (by decide)).trans h.regs_capD
  regs_src := (hreg esSrc (by decide) (by decide)).trans h.regs_src
  regs_base := (hreg esBase (by decide) (by decide)).trans h.regs_base
  regs_frontier := (hreg esFrontier (by decide) (by decide)).trans h.regs_frontier
  regs_zeroP := (hreg esZeroP (by decide) (by decide)).trans h.regs_zeroP
  regs_oneP := (hreg esOneP (by decide) (by decide)).trans h.regs_oneP
  regs_distBase := (hreg esDistBase (by decide) (by decide)).trans h.regs_distBase
  regs_inHeadBase := (hreg esInHeadBase (by decide) (by decide)).trans h.regs_inHeadBase
  regs_inCurBase := (hreg esInCurBase (by decide) (by decide)).trans h.regs_inCurBase
  regs_outHeadBase := (hreg esOutHeadBase (by decide) (by decide)).trans h.regs_outHeadBase
  regs_srcBase := (hreg esSrcBase (by decide) (by decide)).trans h.regs_srcBase
  regs_dstBase := (hreg esDstBase (by decide) (by decide)).trans h.regs_dstBase
  regs_wtBase := (hreg esWtBase (by decide) (by decide)).trans h.regs_wtBase
  regs_actBase := (hreg esActBase (by decide) (by decide)).trans h.regs_actBase
  regs_inNextBase := (hreg esInNextBase (by decide) (by decide)).trans h.regs_inNextBase
  regs_outNextBase := (hreg esOutNextBase (by decide) (by decide)).trans h.regs_outNextBase
private theorem esBaseRegs_of_not_range_fFib {n mCap capD : ℕ} {source : Fin n} {base : ℕ}
    {x y : Data rES} (h : ESBaseRegs n mCap capD source base x)
    (hreg : ∀ j ∉ Set.range fFib, y.regs j = x.regs j) : ESBaseRegs n mCap capD source base y :=
  esBaseRegs_of_eq h fun i hi1 _ => hreg i fun ⟨j, hj⟩ => by
    have hval : j.val = i.val := congrArg Fin.val hj; have hjlt : j.val < 42 := j.isLt; omega
private theorem fibInv_of_es_mem_regs {n capD w base : ℕ} {qState : IndexedMinPQ.State n}
    {x y : Data rES} (hb : y.Bounded w)
    (hreg : ∀ j : Fin FibonacciHeap.rFib, FibonacciHeap.inputReg j = false →
    y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a ∈ (Block.mk base (FibonacciHeap.space n)).footprint, y.mem a = x.mem a)
    (hF : FibonacciHeap.FibInv n capD w base qState (x.comap fFib)) :
    FibonacciHeap.FibInv n capD w base qState (y.comap fFib) :=
  FibonacciHeap.FibInv.supported (x := x.comap fFib) (x' := y.comap fFib)
    (fun j hj => hreg j hj) hmem (hb.comap fFib) hF
private theorem esInv_supported {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : ESInv n mCap capD WMax w base source s x) :
    ESInv n mCap capD WMax w base source s x' := by
  obtain ⟨_, hsrc, hD, hbr, hfib, hlock, loaded, inLists, outLists, hG, hU, hR⟩ := h
  have hm (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a < base + evenShiloachSpace n mCap) :
      x'.mem a = x.mem a := hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hfib_r := esFibReg_of_inputReg hreg
  refine ⟨hb', hsrc, hD,
    esBaseRegs_of_eq hbr (fun i hi1 hi2 => hreg i (by simp [esInputReg]; omega)),
    fibInv_of_es_mem_regs hb' hfib_r (fun a ha => hmem a (esOwns_fib ha)) hfib,
    (hreg esLocked (by decide)).trans hlock, loaded, inLists, outLists,
    esGraph_of_mem_eq (fun a h1 _ h2 => hm a (by omega) h2) hG,
    fun hlf => ⟨(hU hlf).left, (FibonacciHeap.potential_supported hfib_r).trans (hU hlf).right⟩,
    fun hlt => esRepairInv_of_mem_eq (fun a ha => hm a (by rcases ha with h | h | h <;> omega)
      (by unfold evenShiloachSpace; rcases ha with h | h | h <;> omega)) (hR hlt)⟩
private theorem evenShiloachPotential_supported {n mCap capD base : ℕ} {x x' : Data rES}
    (hreg : ∀ i : Fin rES, esInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x'.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base x' = evenShiloachPotential n mCap capD base x :=
  esPot_of_mem_eq (hreg esLocked (by decide)) (esFibReg_of_inputReg hreg) fun a ha =>
    hmem a (by simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace]
               rcases ha with h | h <;> omega)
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
private theorem esArguments_fit {n mCap capD WMax w : ℕ}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} (o : DecrementalSSSPOp n mCap)
    (hv : decrementalValid WMax s o) (i : Fin rES) : Fits w (evenShiloachEncode o i) := by
  cases o with
  | queryDist v =>
    have := v.isLt
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | loadEdge eid u v wt =>
    have := eid.isLt
    have := u.isLt
    have := v.isLt
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
    split_ifs <;> exact hVal.of_le (by omega)
  | finalize =>
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | deleteEdge eid =>
    have := eid.isLt
    simp only [evenShiloachEncode]
    split_ifs <;> exact hVal.of_le (by omega)
  | increaseWeight eid w' =>
    have := eid.isLt
    simp only [evenShiloachEncode, decrementalValid] at hv ⊢
    cases hopt : s.edges eid with
    | none => simp [hopt] at hv
    | some arc =>
      simp only [hopt] at hv
      split_ifs <;> exact hVal.of_le (by omega)
private theorem esEncode_matches {n mCap : ℕ} (o : DecrementalSSSPOp n mCap) (regs : Fin rES → ℕ) :
    evenShiloachArgMatch o (fun i => if esInputReg i then evenShiloachEncode o i else regs i) := by
  cases o <;> simp [evenShiloachArgMatch, evenShiloachEncode, esInputReg]
private theorem esIncCur_eval {w : ℕ} {x : Data rES}
    (h1 : x.regs esO = 1) (hfit : Fits w (x.regs esCur + 1)) :
    evenShiloachSubroutine.incCur.eval w x = some (x.set esCur (x.regs esCur + 1)) := by
  simp [evenShiloachSubroutine, Op.eval_exactBin, BinOp.evalExact, Data.put, h1, hfit]
private theorem fFib_ne_of_ge (j : Fin FibonacciHeap.rFib) {r : Fin rES} (hr : 42 ≤ r.val) :
    fFib j ≠ r := fun h => by
  have hval : j.val = r.val := by simpa [fFib] using congrArg Fin.val h
  have hjlt : j.val < 42 := j.isLt; omega
private theorem set_regs_fFib {x : Data rES} {r : Fin rES} {v : ℕ}
    (hr : 42 ≤ r.val) (j : Fin FibonacciHeap.rFib) : (x.set r v).regs (fFib j) = x.regs (fFib j) :=
  Data.set_regs_of_ne (fFib_ne_of_ge j hr) v
private theorem write_regs_fFib {x : Data rES} {a v : ℕ} (j : Fin FibonacciHeap.rFib) :
    (x.write a v).regs (fFib j) = x.regs (fFib j) := rfl
private theorem esAllocSpan_exec {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) {x : Data rES}
    (hfr : x.regs esFrontier = base)
    (hpar : ∀ j : Fin 4, x.regs (evenShiloachSubroutine.initParams j) =
    ![n, mCap, capD, source.val] j) : ∃ x₁, ExecWithin w esAllocSpan x x₁ 22 ∧ x₁.mem = x.mem ∧
    x₁.regs esBase = base ∧ x₁.regs esFrontier = base + evenShiloachSpace n mCap ∧
    (∀ j : Fin 4, x₁.regs (evenShiloachSubroutine.initParams j) =
    ![n, mCap, capD, source.val] j) := by
  have hn : x.regs esN = n := by simpa [evenShiloachSubroutine] using hpar 0
  have hm : x.regs esMCap = mCap := by simpa [evenShiloachSubroutine] using hpar 1
  have hD : x.regs esCapD = capD := by simpa [evenShiloachSubroutine] using hpar 2
  have hs : x.regs esSrc = source.val := by simpa [evenShiloachSubroutine] using hpar 3
  have hfit : ∀ k ≤ base + evenShiloachSpace n mCap, Fits w k := fun _ hk => hSpace.of_le hk
  wram_exec [esAllocSpan, hfr, hn, hm]
  · refine ⟨rfl, by wram_simp, by wram_simp [evenShiloachSpace]; omega, fun j => ?_⟩
    fin_cases j <;> first | exact hn | exact hm | exact hD | exact hs
private theorem esInitSetup_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8)) {x₁ : Data rES}
    (hb : x₁.Bounded w) (hba : x₁.regs esBase = base)
    (hfr : x₁.regs esFrontier = base + evenShiloachSpace n mCap)
    (hpar : ∀ j : Fin 4, x₁.regs (evenShiloachSubroutine.initParams j) =
    ![n, mCap, capD, source.val] j)
    (hz : ∀ a ∈ (Block.mk base (evenShiloachSpace n mCap)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w esInitSetup x₁ y 45 ∧ y.regs esFrontier = base + evenShiloachSpace n mCap ∧
    ESInv n mCap capD WMax w base source (DecrementalSSSPState.empty n mCap capD source) y ∧
    evenShiloachPotential n mCap capD base y ≤ 0 ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x₁.mem y.mem := by
  have hn : x₁.regs esN = n := by simpa [evenShiloachSubroutine] using hpar 0
  have hm : x₁.regs esMCap = mCap := by simpa [evenShiloachSubroutine] using hpar 1
  have hD : x₁.regs esCapD = capD := by simpa [evenShiloachSubroutine] using hpar 2
  have hs : x₁.regs esSrc = source.val := by simpa [evenShiloachSubroutine] using hpar 3
  have hSfib : Fits w (base + FibonacciHeap.space n) :=
    hSpace.of_le (by unfold FibonacciHeap.space evenShiloachSpace; omega)
  have hKfib : Fits w capD := hVal.of_le (by omega)
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [esInitSetup, hn, hba]
  · have hfib_bnd : ((((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
        fibFrontier base).comap fFib).Bounded w := by
      refine ⟨fun j => ?_, hb.right⟩
      dsimp only [Data.comap, Function.comp_apply]
      by_cases h1 : fFib j = fibFrontier
      · rw [h1, Data.set_regs_self]
        exact hSpace.of_le (by omega)
      · rw [Data.set_regs_of_ne h1]
        by_cases h2 : fFib j = fibN
        · rw [h2, Data.set_regs_self]
          exact hVal.of_le (by omega)
        · rw [Data.set_regs_of_ne h2, Data.set_regs_of_ne (fFib_ne_of_ge j (by decide)),
            Data.set_regs_of_ne (fFib_ne_of_ge j (by decide)),
            Data.set_regs_of_ne (fFib_ne_of_ge j (by decide))]
          exact hb.left (fFib j)
    obtain ⟨x₃, hfib_exec, hfib_fr, hfib_rep, hfib_pot, hfib_mod, hfib_regs⟩ :=
      (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib).initFresh_rename fFib_injective
        hfib_bnd (by wram_simp [fibFrontier, fFib])
        (fun j => by
          fin_cases j
          simp only [FibonacciHeap.code, Fin.zero_eta, Matrix.cons_val_zero, fibN, fibFrontier]
          rw [Data.set_regs_of_ne (by decide), Data.set_regs_self])
        (fun a ha => hz a (esOwns_fib ha))
    refine WP.of_execWithin hfib_exec ?_
    have hr_es (i : Fin rES) (hi : 42 ≤ i.val) :
        x₃.regs i = (((((x₁.set esZeroP 0).set esOneP 1).set esLocked 0).set fibN n).set
          fibFrontier base).regs i :=
      hfib_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j hi hj
    have hfib_fr' : x₃.regs fibFrontier = base + (9 * n + 1) := hfib_fr
    have hx₃_n : x₃.regs esN = n := (hr_es esN (by decide)).trans (by wram_simp [hn])
    have hx₃_m : x₃.regs esMCap = mCap := (hr_es esMCap (by decide)).trans (by wram_simp [hm])
    have hx₃_D : x₃.regs esCapD = capD := (hr_es esCapD (by decide)).trans (by wram_simp [hD])
    have hx₃_src : x₃.regs esSrc = source.val := (hr_es esSrc (by decide)).trans (by wram_simp [hs])
    have hx₃_base : x₃.regs esBase = base := (hr_es esBase (by decide)).trans (by wram_simp [hba])
    have hx₃_fr : x₃.regs esFrontier = base + evenShiloachSpace n mCap :=
      (hr_es esFrontier (by decide)).trans (by wram_simp [hfr])
    have hx₃_z : x₃.regs esZeroP = 0 := (hr_es esZeroP (by decide)).trans (by wram_simp)
    have hx₃_o : x₃.regs esOneP = 1 := (hr_es esOneP (by decide)).trans (by wram_simp)
    have hx₃_l : x₃.regs esLocked = 0 := (hr_es esLocked (by decide)).trans (by wram_simp)
    wram_exec [hfib_fr', hx₃_n, hx₃_m]
    · intro hby
      have hy_mem_es (a : ℕ) (h1 : base + (9 * n + 1) ≤ a)
          (h2 : a < base + evenShiloachSpace n mCap) : x₃.mem a = 0 := by
        rw [esMem_eq_of_fib hfib_mod h1]
        exact hz a (by simp only [Block.mem_footprint, Block.Owns]; omega)
      refine ⟨by simp [SubroutineBase.initTime],
        by wram_simp [hx₃_fr], ?_, ?_, esModifies_fib hfib_mod⟩
      · refine ⟨hby, rfl, rfl, ?_, ?_, ?_, ∅, (fun _ => []), (fun _ => []), ?_,
          fun _ => ⟨by simp, (FibonacciHeap.potential_supported fun j _ => by
            simp (disch := decide) only [Data.comap, Function.comp_apply, set_regs_fFib]).trans
            (Nat.le_zero.mp hfib_pot)⟩,
          by simp [DecrementalSSSPState.empty]⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals wram_simp [hx₃_n, hx₃_m, hx₃_D, hx₃_src, hx₃_base, hx₃_fr, hx₃_z, hx₃_o]
          all_goals omega
        · exact fibInv_of_es_mem_regs (x := x₃) hby
            (fun j _ => by simp (disch := decide) only [set_regs_fFib])
            (fun _ _ => rfl) hfib_rep
        · wram_simp [hx₃_l, DecrementalSSSPState.empty]
          rfl
        · refine ⟨?_, ?_, by simp, by simp, by simp, ?_⟩
          · intro v
            simp only [esInHeadOf, Data.set_mem]
            rw [hy_mem_es _ (by omega) (by unfold evenShiloachSpace; have := v.isLt; omega)]
            exact .nil
          · intro v
            simp only [esOutHeadOf, Data.set_mem]
            rw [hy_mem_es _ (by omega) (by unfold evenShiloachSpace; have := v.isLt; omega)]
            exact .nil
          · intro e
            simp only [DecrementalSSSPState.empty, esActOf, Data.set_mem]
            exact hy_mem_es _ (by omega) (by unfold evenShiloachSpace; have := e.isLt; omega)
      · simp only [evenShiloachPotential]
        wram_simp [hx₃_l]

/-- `esQueryDistCode` reads `exactTruncatedDist s v` in `2` instructions (`Modifies ∅`,
  `ΔΦ = 0`). -/
private theorem esQueryDistCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {x : Data rES} (v : Fin n)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.queryDist v)) (harg : x.regs esArg0 = v.val) :
    ∃ y, Exec w esQueryDistCode x y 2 ∧ y.mem = x.mem ∧ y.regs esOut = exactTruncatedDist s v ∧
    ESInv n mCap capD WMax w base source s y ∧
    evenShiloachPotential n mCap capD base y = evenShiloachPotential n mCap capD base x := by
  have ⟨hb, _, hD, hbr, _, _, loaded, inLists, outLists, hG, _, hR⟩ := hinv
  have hfit_addr : Fits w (base + (9 * n + 1) + v.val) :=
    (hbr.regs_frontier ▸ hb.left esFrontier).of_le
      (by unfold evenShiloachSpace; have := v.isLt; omega)
  let y := (x.set esT0 (base + (9 * n + 1) + v.val)).set esOut (esDistOf n base x v)
  have hexec : Exec w esQueryDistCode x y 2 := by
    apply WP.Exact.exec
    wram_exec [esQueryDistCode, hbr.regs_distBase, harg, esDistOf, y]
    rfl
  have hreg_p : ∀ i : Fin rES, esInputReg i = false → y.regs i = x.regs i := fun i hi => by
    have h1 : i ≠ esOut := fun h => by
      subst h
      simp [esInputReg] at hi
    have h2 : i ≠ esT0 := fun h => by
      subst h
      simp [esInputReg] at hi
    simp [y, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
  have hy_bnd : y.Bounded w := by
    refine ⟨fun i => ?_, hb.right⟩
    by_cases h1 : i = esOut
    · subst h1
      simp only [y, Data.set_regs_self, esDistOf]
      exact hb.right _
    · by_cases h2 : i = esT0
      · subst h2
        simp only [y, Data.set_regs_of_ne h1, Data.set_regs_self]
        exact hfit_addr
      · simp only [y, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
        exact hb.left i
  refine ⟨y, hexec, rfl, ?_, esInv_supported hreg_p (fun _ _ => rfl) hy_bnd hinv,
    evenShiloachPotential_supported hreg_p (fun _ _ => rfl)⟩
  simp only [y, Data.set_regs_self]
  exact esRepairInv_dist_eq_exact hD hG (hR hval) v

private theorem ESGraphInv.loadEdge {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    {eid : Fin mCap} {u v : Fin n} {wt : ℕ}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hfresh : eid ∉ loaded) (hwt_pos : 0 < wt) (hwt_le : wt ≤ WMax)
    (hsrc_upd : esSrcOf n mCap base y = Function.update (esSrcOf n mCap base x) eid u.val)
    (hdst_upd : esDstOf n mCap base y = Function.update (esDstOf n mCap base x) eid v.val)
    (hwt_upd : esWtOf n mCap base y = Function.update (esWtOf n mCap base x) eid wt)
    (hact_upd : esActOf n mCap base y = Function.update (esActOf n mCap base x) eid 1)
    (hinh_upd : esInHeadOf n base y = Function.update (esInHeadOf n base x) v (eid.val + 1))
    (hinn_upd : esInNextOf n mCap base y =
      Function.update (esInNextOf n mCap base x) eid (esInHeadOf n base x v))
    (houth_upd : esOutHeadOf n base y = Function.update (esOutHeadOf n base x) u (eid.val + 1))
    (houtn_upd : esOutNextOf n mCap base y =
      Function.update (esOutNextOf n mCap base x) eid (esOutHeadOf n base x u)) :
    ESGraphInv n mCap WMax base
      { s with edges := Function.update s.edges eid (some ⟨u, v, wt⟩) } (insert eid loaded)
      (Function.update inLists v (eid :: inLists v))
      (Function.update outLists u (eid :: outLists u)) y := by
  have he_not_in : eid ∉ inLists v := fun hm => hfresh ((hG.in_mem v eid).mp hm).left
  have he_not_out : eid ∉ outLists u := fun hm => hfresh ((hG.out_mem u eid).mp hm).left
  have hmem_upd : ∀ {lists : Fin n → List (Fin mCap)} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      ∀ z e, e ∈ Function.update lists w₀ (eid :: lists w₀) z ↔
        e ∈ insert eid loaded ∧ Function.update endp eid w₀.val e = z.val := by
    intro lists endp w₀ hmem z e
    by_cases hzw : z = w₀
    · subst hzw
      simp only [Function.update_self, List.mem_cons, Finset.mem_insert]
      by_cases hee : e = eid
      · subst hee
        simp [Function.update_self]
      · simp only [hee, false_or, Function.update_of_ne hee, hmem z e]
    · simp only [Function.update_of_ne hzw, Finset.mem_insert]
      by_cases hee : e = eid
      · subst e
        simp only [Function.update_self, true_or, true_and]
        exact ⟨fun h => absurd ((hmem z eid).mp h).left hfresh,
          fun h => absurd (Fin.ext h.symm) hzw⟩
      · simp only [hee, false_or, Function.update_of_ne hee, hmem z e]
  have hind_upd : ∀ {lists : Fin n → List (Fin mCap)} {hd hd' : Fin n → ℕ}
      {nxt nxt' : Fin mCap → ℕ} {endp : Fin mCap → ℕ} {w₀ : Fin n},
      (∀ z, IndList nxt (hd z) (lists z)) →
      (∀ z e, e ∈ lists z ↔ e ∈ loaded ∧ endp e = z.val) →
      hd' = Function.update hd w₀ (eid.val + 1) →
      nxt' = Function.update nxt eid (hd w₀) →
      eid ∉ lists w₀ →
      ∀ z, IndList nxt' (hd' z) (Function.update lists w₀ (eid :: lists w₀) z) := by
    intro lists hd hd' nxt nxt' endp w₀ hind hmem hhd hnxt hne z
    rw [hnxt, hhd]
    by_cases hzw : z = w₀
    · subst hzw
      simp only [Function.update_self]
      exact (hind z).prepend hne
    · simp only [Function.update_of_ne hzw]
      refine (hind z).congr_next fun e' he' => ?_
      have hne' : e' ≠ eid := fun h => hfresh (h ▸ ((hmem z e').mp he').left)
      exact Function.update_of_ne hne' _ _
  refine ⟨hind_upd hG.in_ind hG.in_mem hinh_upd hinn_upd he_not_in,
    hind_upd hG.out_ind hG.out_mem houth_upd houtn_upd he_not_out, ?_, ?_, ?_, ?_⟩
  · rw [hdst_upd]
    exact hmem_upd hG.in_mem
  · rw [hsrc_upd]
    exact hmem_upd hG.out_mem
  · intro e he
    rw [hsrc_upd, hdst_upd, hwt_upd]
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [Function.update_self, u.isLt, v.isLt, hwt_pos, hwt_le]
    · have hne : e ≠ eid := fun h => hfresh (h ▸ he')
      simp only [Function.update_of_ne hne]
      exact hG.loaded_bounds e he'
  · intro e
    rw [hact_upd, hsrc_upd, hdst_upd, hwt_upd]
    by_cases hee : e = eid
    · subst hee
      simp [Function.update_self]
    · simp only [Function.update_of_ne hee]
      have hm := hG.edges_match e
      cases hopt : s.edges e with
      | none => simpa [hopt] using hm
      | some arc =>
        simp only [hopt] at hm ⊢
        exact ⟨Finset.mem_insert_of_mem hm.left, hm.right⟩

/-- `esLoadEdgeCode` appends edge `(eid, u, v, wt)` to `inAdj[v]` and `outAdj[u]` in `19`
instructions while `locked = false` (`ΔΦ = 0`). -/
private theorem esLoadEdgeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap) (u v : Fin n) (wt : ℕ)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.loadEdge eid u v wt))
    (h0 : x.regs esArg0 = eid.val) (h1 : x.regs esArg1 = u.val)
    (h2 : x.regs esArg2 = v.val) (h3 : x.regs esArg3 = wt) :
    ∃ y, ExecWithin w esLoadEdgeCode x y 19 ∧ ESInv n mCap capD WMax w base source
    { s with edges := Function.update s.edges eid (some ⟨u, v, wt⟩) } y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    evenShiloachPotential n mCap capD base y = 0 := by
  obtain ⟨hlock_s, hnone, hwt_pos, hwt_le⟩ := hval
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, hU, _⟩ := hinv
  have hSpace : Fits w (base + evenShiloachSpace n mCap) := hbr.regs_frontier ▸ hb.left esFrontier
  have he_not_loaded : eid ∉ loaded := fun hmem => by
    have := (hU hlock_s).left eid hmem
    simp [Option.isNone_iff_eq_none.mp hnone] at this
  have he_lt := eid.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [esLoadEdgeCode, hbr.regs_srcBase, hbr.regs_dstBase, hbr.regs_wtBase, hbr.regs_actBase,
    hbr.regs_inHeadBase, hbr.regs_inNextBase, hbr.regs_outHeadBase, hbr.regs_outNextBase,
    hbr.regs_oneP, h0, h1, h2, h3]
  · intro hy_bnd
    refine ⟨le_rfl, ⟨hy_bnd, hsrc_s, hD_s,
      esBaseRegs_of_eq hbr (fun i hi1 hi2 => by wram_simp),
      fibInv_of_es_mem_regs (x := x) hy_bnd
        (fun j _ => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
        (fun a ha => by
          simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha
          wram_simp) hfib,
      (by wram_simp : _ = x.regs esLocked).trans hlock_x, insert eid loaded,
      Function.update inLists v (eid :: inLists v), Function.update outLists u (eid :: outLists u),
      ?_, fun _ => ⟨fun e he => ?_,
        (FibonacciHeap.potential_supported fun j _ => by
          dsimp only [Data.comap, Function.comp_apply]
          simp (disch := decide) only [set_regs_fFib, write_regs_fFib]).trans (hU hlock_s).right⟩,
      fun h => by simp [hlock_s] at h⟩,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
        wram_simp,
      by
        unfold evenShiloachPotential
        wram_simp [hlock_x, hlock_s]
        simp⟩
    · refine hG.loadEdge he_not_loaded hwt_pos hwt_le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
      | (funext e
         simp only [esSrcOf, esDstOf, esWtOf, esActOf, esInNextOf, esOutNextOf,
           esInHeadOf, esOutHeadOf]
         by_cases h : e = eid
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := e.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
      | (funext z
         simp only [esInHeadOf]
         by_cases h : z = v
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := z.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
      | (funext z
         simp only [esOutHeadOf]
         by_cases h : z = u
         · subst h
           rw [Function.update_self]
           wram_simp
         · rw [Function.update_of_ne h]
           have := Fin.val_ne_of_ne h
           have := z.isLt
           simp (disch := omega) only [Data.write_mem, Data.set_mem, Function.update_of_ne]
           rfl)
    · rcases Finset.mem_insert.mp he with rfl | he'
      · simp [Function.update_self]
      · have hne : e ≠ eid := fun h => he_not_loaded (h ▸ he')
        simp only [Function.update_of_ne hne]
        exact (hU hlock_s).left e he'

/-! ### Even-Shiloach Scan, Outgoing Notification, and Orphan-Repair Loop Proofs -/
private theorem finset_sum_update_eq {α : Type*} (s : Finset α) (f g : α → ℕ)
    {a : α} (ha : a ∈ s) (heq : ∀ b ∈ s, b ≠ a → g b = f b) :
    (∑ b ∈ s, g b) + f a = (∑ b ∈ s, f b) + g a := by
  classical
  rw [← Finset.add_sum_erase s g ha, ← Finset.add_sum_erase s f ha]
  have hrest : ∑ b ∈ s.erase a, g b = ∑ b ∈ s.erase a, f b :=
    Finset.sum_congr rfl fun b hb => heq b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  rw [hrest]; omega
private structure ESScanInv (n mCap capD w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (inLists : Fin n → List (Fin mCap))
    (x : Data rES) (x₀ : Fin n) (suf₀ : List (Fin mCap)) (z : Data rES) : Prop where
  bnd : z.Bounded w
  br : ESBaseRegs n mCap capD source base z
  lock : z.regs esLocked = x.regs esLocked
  t0 : z.regs esT0 = x₀.val
  t2 : z.regs esT2 = esDistOf n base x x₀
  t3 : z.regs esT3 = esInCurOf n base z x₀
  fib_r : ∀ j : Fin FibonacciHeap.rFib, z.regs (fFib j) = x.regs (fFib j)
  mem_ne : ∀ a, a ≠ base + (11 * n + 1) + x₀.val → z.mem a = x.mem a
  split : ∃ pre' suf', inLists x₀ = pre' ++ suf' ∧
    IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) suf' ∧
    suf'.length ≤ suf₀.length ∧
    (∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) ∧
    (z.regs esT7 = 0 → (z.regs esT3 = 0 ∧ suf' = []) ∨
      (z.regs esT3 ≠ 0 ∧ ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
        esDistOf n base z arc.src + arc.weight ≤ esDistOf n base z x₀)) ∧
    (z.regs esT7 ≠ 0 → 0 < z.regs esT3)

private def esScanPot (n mCap base : ℕ) (x₀ : Fin n) (z : Data rES) : ℕ :=
  esInCredit * (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
    if 0 < z.regs esT7 then 21 else 0

private theorem esScanInv_advance {n mCap capD w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {inLists : Fin n → List (Fin mCap)}
    {x z y' : Data rES} {x₀ : Fin n} {suf₀ pre' rest : List (Fin mCap)} {e : Fin mCap}
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (ht7_pos : 0 < z.regs esT7)
    (hsp' : inLists x₀ = pre' ++ e :: rest)
    (hne_e : e ∉ rest)
    (hind_rest : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest)
    (hcur_eq : z.regs esT3 = e.val + 1) (hlen' : (e :: rest).length ≤ suf₀.length)
    (hpre' : ∀ e' ∈ pre', ∀ arc : WeightedArc n, s.edges e' = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight)
    (hy'_bnd : y'.Bounded w) (hy'_br : ESBaseRegs n mCap capD source base y')
    (hy'_lock : y'.regs esLocked = x.regs esLocked)
    (hy'_t0 : y'.regs esT0 = x₀.val) (hy'_t2 : y'.regs esT2 = esDistOf n base x x₀)
    (hy'_t3 : y'.regs esT3 = esInNextOf n mCap base z e)
    (hy'_t7 : y'.regs esT7 = if 0 < esInNextOf n mCap base z e then 1 else 0)
    (hy'_fib : ∀ j : Fin FibonacciHeap.rFib, y'.regs (fFib j) = x.regs (fFib j))
    (hy'_mem : ∀ a, a ≠ base + (11 * n + 1) + x₀.val → y'.mem a = x.mem a)
    (hy'_cur : esInCurOf n base y' x₀ = esInNextOf n mCap base z e)
    (he_strict : ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight) :
    ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have hdist_z : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
  have hinn_y : esInNextOf n mCap base y' = esInNextOf n mCap base z :=
    memSlice_eq fun a ha1 _ => (hy'_mem a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hdist_y : esDistOf n base y' = esDistOf n base z :=
    memSlice_eq fun a _ ha2 => (hy'_mem a (by omega)).trans (hI.mem_ne a (by omega)).symm
  have hind_y : IndList (esInNextOf n mCap base y') (esInCurOf n base y' x₀) rest := by
    rw [hinn_y, hy'_cur]
    exact hind_rest
  have hwalk_z : (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length =
      rest.length + 1 := by
    have hcons : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) := by
      rw [← hI.t3, hcur_eq]
      exact .cons hne_e hind_rest
    rw [hcons.walkList_mCap]
    simp
  refine ⟨⟨hy'_bnd, hy'_br, hy'_lock, hy'_t0, hy'_t2, hy'_t3.trans hy'_cur.symm, hy'_fib, hy'_mem,
    pre' ++ [e], rest, by simp [hsp'], hind_y, by simp at hlen'; omega,
    fun e' he' arc' hopt' => by
      rw [hdist_y]
      rcases List.mem_append.mp he' with h1 | h2
      · exact hpre' e' h1 arc' hopt'
      · simp only [List.mem_singleton] at h2
        subst h2
        rw [hdist_z]
        exact he_strict arc' hopt',
    fun h7 => by
      have hnxt0 : esInNextOf n mCap base z e = 0 := by
        rw [hy'_t7] at h7
        split_ifs at h7
        omega
      rw [hnxt0] at hind_rest
      cases hind_rest
      exact Or.inl ⟨hy'_t3.trans hnxt0, rfl⟩,
    fun h7 => by
      rw [hy'_t7] at h7
      rw [hy'_t3]
      split_ifs at h7 <;> omega⟩, ?_⟩
  simp only [esScanPot, hwalk_z, hind_y.walkList_mCap, esInCredit]
  split_ifs <;> omega

private theorem esScanBody_some_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {x₀ : Fin n} {suf₀ pre' rest : List (Fin mCap)} {e : Fin mCap} {arc : WeightedArc n}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (ht7_pos : 0 < z.regs esT7) (hsp' : inLists x₀ = pre' ++ e :: rest)
    (hne_e : e ∉ rest)
    (hind_rest : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest)
    (hcv : esInCurOf n base z x₀ = e.val + 1)
    (hlen' : (e :: rest).length ≤ suf₀.length)
    (hpre' : ∀ e' ∈ pre', ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      esDistOf n base z x₀ < esDistOf n base z arc'.src + arc'.weight)
    (hopt : s.edges e = some arc) :
    ∃ y' T', ExecWithin w esScanBody z y' T' ∧
      ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      T' + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have he_lt := e.isLt
  have hcur_eq : z.regs esT3 = e.val + 1 := hI.t3.trans hcv
  have hdist_z : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hI.mem_ne a (by omega)
  have hact_z : esActOf n mCap base z = esActOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hI.mem_ne a (by omega)
  have he_loaded : e ∈ loaded := ((hG.in_mem x₀ e).mp (by rw [hsp']; simp)).left
  obtain ⟨_, _, _, hwt_le⟩ := hG.loaded_bounds e he_loaded
  have hm_e := hG.edges_match e
  rw [hopt] at hm_e
  obtain ⟨_, hact1_x, hsrc_eq_x, _, hwt_eq_x⟩ := hm_e
  have hact1 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := by
    change esActOf n mCap base z e = 1
    rw [hact_z]
    exact hact1_x
  have hsrc_e : z.mem (base + (13 * n + 1) + e.val) = arc.src.val :=
    (hI.mem_ne _ (by omega)).trans hsrc_eq_x
  have hwt_e : z.mem (base + (13 * n + 1) + 2 * mCap + e.val) = arc.weight :=
    (hI.mem_ne _ (by omega)).trans hwt_eq_x
  have hdu_eq : z.mem (base + (9 * n + 1) + arc.src.val) = esDistOf n base x arc.src :=
    congrFun hdist_z arc.src
  have hdu_le : esDistOf n base x arc.src ≤ capD + 1 := hdist_le arc.src
  have hsrc_lt := arc.src.isLt
  by_cases hlt_cand : esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight
  · suffices hwp : ∃ y', ExecWithin w esScanBody z y' 21 ∧
        ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
        21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
      obtain ⟨y', h1, h2, h3⟩ := hwp
      exact ⟨y', 21, h1, h2, h3⟩
    refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
    wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
      hI.br.regs_srcBase, hI.br.regs_distBase, hI.br.regs_wtBase, hI.br.regs_inNextBase,
      hI.br.regs_inCurBase, hcur_eq, hI.t0, hI.t2, hact1, hsrc_e, hwt_e, hdu_eq]
    all_goals
      intro hby
      exact ⟨by omega, esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre'
        hby (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp))
        (by wram_simp [hI.lock]) (by wram_simp [hI.t0]) (by wram_simp [hI.t2])
        (by wram_simp [esInNextOf]) (by wram_simp [esInNextOf, hc])
        (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
        (fun a ha => by wram_simp [hI.mem_ne a ha])
        (by simp only [esInCurOf, esInNextOf]; wram_simp)
        (fun a ha => by rw [hopt, Option.some.injEq] at ha; subst ha; exact hlt_cand)⟩
  · suffices hwp : ∃ y', ExecWithin w esScanBody z y' 18 ∧
        ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
        18 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
      obtain ⟨y', h1, h2, h3⟩ := hwp
      exact ⟨y', 18, h1, h2, h3⟩
    refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
    wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
      hI.br.regs_srcBase, hI.br.regs_distBase, hI.br.regs_wtBase, hcur_eq, hI.t2,
      hact1, hsrc_e, hwt_e, hdu_eq]
    · intro hby
      have hind_z : IndList (esInNextOf n mCap base z) (esInCurOf n base z x₀) (e :: rest) :=
        hcv ▸ .cons hne_e hind_rest
      refine ⟨by omega, ⟨hby, esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp),
        by wram_simp [hI.lock], by wram_simp [hI.t0], by wram_simp [hI.t2],
        by wram_simp [hI.t3, esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib, hI.fib_r],
        hI.mem_ne, pre', e :: rest, hsp', hind_z, hlen', hpre',
        fun _ => Or.inr ⟨by wram_simp [hcur_eq]; omega, e, rest, arc, rfl, hopt, by
          change esDistOf n base z arc.src + arc.weight ≤ esDistOf n base z x₀
          rw [hdist_z]
          omega⟩,
        fun h7 => by
          wram_simp at h7
          exact absurd rfl h7⟩, ?_⟩
      simp only [esScanPot, esInCurOf, Data.set_mem, Data.set_regs_self]
      have hwz := hind_z.walkList_mCap
      change 18 + 2 + (esInCredit *
        (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
        (if 0 < 0 then 21 else 0)) ≤ esInCredit *
        (walkList (esInNextOf n mCap base z) mCap (esInCurOf n base z x₀)).length +
        (if 0 < z.regs esT7 then 21 else 0)
      rw [hwz]
      split_ifs <;> omega

private theorem esScanBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {x₀ : Fin n} {suf₀ : List (Fin mCap)}
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (hI : ESScanInv n mCap capD w base source s inLists x x₀ suf₀ z)
    (hc : (Cond.lt esZeroP esT7).Holds z) :
    ∃ y' T', ExecWithin w esScanBody z y' T' ∧
      ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
      T' + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z := by
  have hx₀_lt := x₀.isLt
  have ht7_pos : 0 < z.regs esT7 := by
    simp only [Cond.holds_lt, hI.br.regs_zeroP] at hc
    exact hc
  obtain ⟨pre', suf', hsp', hind', hlen', hpre', _, hpos'⟩ := hI.split
  have ht3_pos : 0 < z.regs esT3 := hpos' (by omega)
  have hact_z : esActOf n mCap base z = esActOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hI.mem_ne a (by omega)
  cases hsuf_cases : suf' with
  | nil =>
    rw [hsuf_cases] at hind'
    generalize hcv : esInCurOf n base z x₀ = cv at hind'
    cases hind'
    have := hI.t3
    omega
  | cons e rest =>
    rw [hsuf_cases] at hind' hsp' hlen'
    generalize hcv : esInCurOf n base z x₀ = cv at hind'
    cases hind' with
    | cons hne_e hind_rest =>
      have hcur_eq : z.regs esT3 = e.val + 1 := hI.t3.trans hcv
      have he_lt := e.isLt
      cases hopt : s.edges e with
      | none =>
        have hm_e := hG.edges_match e
        rw [hopt] at hm_e
        have hact0 : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 0 := by
          change esActOf n mCap base z e = 0
          rw [hact_z]
          exact hm_e
        suffices hwp : ∃ y', ExecWithin w esScanBody z y' 21 ∧
            ESScanInv n mCap capD w base source s inLists x x₀ suf₀ y' ∧
            21 + 2 + esScanPot n mCap base x₀ y' ≤ esScanPot n mCap base x₀ z by
          obtain ⟨y', h1, h2, h3⟩ := hwp
          exact ⟨y', 21, h1, h2, h3⟩
        refine WP.exists_execWithin (WP.bounded hI.bnd ?_)
        wram_exec [esScanBody, hI.br.regs_oneP, hI.br.regs_zeroP, hI.br.regs_actBase,
          hI.br.regs_inNextBase, hI.br.regs_inCurBase, hcur_eq, hI.t0, hact0]
        all_goals
          intro hby
          exact ⟨by omega, esScanInv_advance hI ht7_pos hsp' hne_e hind_rest hcur_eq hlen' hpre'
            hby (esBaseRegs_of_eq hI.br (fun i _ _ => by wram_simp))
            (by wram_simp [hI.lock]) (by wram_simp [hI.t0]) (by wram_simp [hI.t2])
            (by wram_simp [esInNextOf]) (by wram_simp [esInNextOf, hc])
            (fun j => by simp (disch := decide) only [set_regs_fFib, Data.write_regs, hI.fib_r])
            (fun a ha => by wram_simp [hI.mem_ne a ha])
            (by simp only [esInCurOf, esInNextOf]; wram_simp)
            (fun _ h => by rw [hopt] at h; cases h)⟩
      | some arc =>
        exact esScanBody_some_step hSpace hVal hG hdist_le hI ht7_pos hsp' hne_e hind_rest hcv
          hlen' hpre' hopt

private theorem esScanInCurCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {x : Data rES} (x₀ : Fin n) {pre suf : List (Fin mCap)}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_le : ∀ v : Fin n, esDistOf n base x v ≤ capD + 1)
    (ht0 : x.regs esT0 = x₀.val) (ht2 : x.regs esT2 = esDistOf n base x x₀)
    (hsplit : inLists x₀ = pre ++ suf)
    (hsuf_ind : IndList (esInNextOf n mCap base x) (esInCurOf n base x x₀) suf)
    (hpre : ∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
    esDistOf n base x x₀ < esDistOf n base x arc.src + arc.weight) :
    ∃ y t pre' suf', ExecWithin w esScanInCurCode x y t ∧ y.Bounded w ∧
    ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = x.regs esLocked ∧
    y.regs esT0 = x₀.val ∧ y.regs esT2 = esDistOf n base x x₀ ∧
    y.regs esT3 = esInCurOf n base y x₀ ∧
    (∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j)) ∧
    (∀ a, a ≠ base + (11 * n + 1) + x₀.val → y.mem a = x.mem a) ∧ inLists x₀ = pre' ++ suf' ∧
    IndList (esInNextOf n mCap base y) (esInCurOf n base y x₀) suf' ∧ suf'.length ≤ suf.length ∧
    t + esInCredit * suf'.length ≤ 28 + esInCredit * suf.length ∧
    (∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
    esDistOf n base y x₀ < esDistOf n base y arc.src + arc.weight) ∧
    (y.regs esT3 = 0 → suf' = []) ∧
    (y.regs esT3 ≠ 0 → ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
    esDistOf n base y arc.src + arc.weight ≤ esDistOf n base y x₀) := by
  have hSpace : Fits w (base + evenShiloachSpace n mCap) := hbr.regs_frontier ▸ hb.left esFrontier
  have hx₀_lt := x₀.isLt
  have hinit : ∃ x₁, ExecWithin w (ram_exact[ esT1 ← esInCurBase + esT0; esT3 ← *esT1;
      if esZeroP < esT3 then [ esT7 ← esOneP ] else [ esT7 ← esZeroP ]]) x x₁ 5 ∧
      x₁.mem = x.mem ∧ ESScanInv n mCap capD w base source s inLists x x₀ suf x₁ := by
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec [hbr.regs_inCurBase, hbr.regs_zeroP, hbr.regs_oneP, ht0]
    · intro hbx₁
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by wram_simp, by wram_simp [ht0], by wram_simp [ht2], by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun h7 => by wram_simp at h7, fun _ => by wram_simp; omega⟩
    · intro hbx₁
      have hcur0 : esInCurOf n base x x₀ = 0 := by
        change x.mem (base + (11 * n + 1) + x₀.val) = 0
        omega
      have hsuf0 : suf = [] := by
        rw [hcur0] at hsuf_ind
        cases hsuf_ind
        rfl
      refine ⟨by omega, rfl, hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        by wram_simp, by wram_simp [ht0], by wram_simp [ht2], by wram_simp [esInCurOf],
        fun j => by simp (disch := decide) only [set_regs_fFib], fun _ _ => rfl,
        pre, suf, hsplit, hsuf_ind, le_rfl, hpre,
        fun _ => Or.inl ⟨by wram_simp; exact hcur0, hsuf0⟩,
        fun h7 => by
          wram_simp at h7
          exact absurd rfl h7⟩
  obtain ⟨x₁, hx₁_exec, hx₁_mem, hI_x₁⟩ := hinit
  obtain ⟨y, T_loop, hloop_exec, hIy, hexit, hpot_loop⟩ := ExecWithin.loop_potential_retain
    (ESScanInv n mCap capD w base source s inLists x x₀ suf) (esScanPot n mCap base x₀)
    (fun z hI hc => esScanBody_step hSpace hVal hG hdist_le hI hc) hI_x₁
  obtain ⟨pre', suf', hsp', hind', hlen', hpre', hexit_spec, _⟩ := hIy.split
  have ht7_zero : y.regs esT7 = 0 := by
    simp only [Cond.holds_lt, hIy.br.regs_zeroP, not_lt, Nat.le_zero] at hexit
    exact hexit
  have hΦ_y : esScanPot n mCap base x₀ y = esInCredit * suf'.length := by
    simp only [esScanPot, ht7_zero, lt_irrefl, ↓reduceIte, Nat.add_zero, hind'.walkList_mCap]
  have hΦ_x₁ : esScanPot n mCap base x₀ x₁ ≤ esInCredit * suf.length + 21 := by
    simp only [esScanPot]
    have h1 : IndList (esInNextOf n mCap base x₁) (esInCurOf n base x₁ x₀) suf := by
      rw [show esInNextOf n mCap base x₁ = esInNextOf n mCap base x by
          funext e; simp [esInNextOf, hx₁_mem],
        show esInCurOf n base x₁ x₀ = esInCurOf n base x x₀ by simp [esInCurOf, hx₁_mem]]
      exact hsuf_ind
    rw [h1.walkList_mCap]
    split_ifs <;> omega
  have hspec := hexit_spec ht7_zero
  refine ⟨y, 5 + T_loop, pre', suf', execWithin_append hx₁_exec hloop_exec,
    hIy.bnd, hIy.br, hIy.lock, hIy.t0, hIy.t2, hIy.t3, hIy.fib_r, hIy.mem_ne, hsp', hind', hlen',
    by omega, hpre', fun h0 => hspec.elim (fun h => h.right) (fun h => absurd h0 h.left),
    fun hne => hspec.elim (fun h => absurd h.left hne) (fun h => h.right)⟩
private theorem esPotential_eq_locked {n mCap capD w base : ℕ} {qState : IndexedMinPQ.State n}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES} (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hin : ∀ v : Fin n, IndList (esInNextOf n mCap base x) (esInHeadOf n base x v) (inLists v))
    (hout : ∀ v : Fin n,
    IndList (esOutNextOf n mCap base x) (esOutHeadOf n base x v) (outLists v)) :
    evenShiloachPotential n mCap capD base x = FibonacciHeap.potential (x.comap fFib) +
    esQueueCredit n * (IndexedMinPQ.dom qState).card +
    esVertCredit n * (∑ v : Fin n, (capD + 1 - esDistOf n base x v)) +
    esOutCredit n * (∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base x v)) +
    esInCredit * (∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base x v) +
    (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)) := by
  have hsz : (x.comap fFib).regs FibonacciHeap.szReg = (IndexedMinPQ.dom qState).card := by
    obtain ⟨_, _, _, _, _, _, hsz, _, _, _, _⟩ := hfib.right.right
    exact hsz
  simp only [evenShiloachPotential, hlock, one_ne_zero, ↓reduceIte, hsz]
  congr 1
  · congr 1
    congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [(hout v).walkList_mCap]
  · congr 1
    exact Finset.sum_congr rfl fun v _ => by rw [(hin v).walkList_mCap]

/-! ### Reusable Even-Shiloach Framing & `FibonacciHeap` Step Helpers -/
private theorem esGraph_of_non_dist_cur {n mCap WMax base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    (hmem : ∀ a, base + (10 * n + 1) ≤ a →
    (a < base + (11 * n + 1) ∨ base + (12 * n + 1) ≤ a) → y.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x) :
    ESGraphInv n mCap WMax base s loaded inLists outLists y :=
  esGraph_of_mem_eq (fun a h1 h2 _ => hmem a h1 h2) hG
private theorem esBaseRegs_regs_eq {n mCap capD : ℕ} {source : Fin n} {base : ℕ}
    {x y : Data rES} (hx : ESBaseRegs n mCap capD source base x)
    (hy : ESBaseRegs n mCap capD source base y)
    {i : Fin rES} (h1 : 42 ≤ i.val) (h2 : i.val ≤ 59) : y.regs i = x.regs i := by
  have hk : ∀ (k : Fin rES), i.val = k.val → y.regs k = x.regs k → y.regs i = x.regs i := by
    intro k hk h; rw [Fin.ext hk]; exact h
  have hcases : i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 ∨ i.val = 46 ∨ i.val = 47 ∨
      i.val = 48 ∨ i.val = 49 ∨ i.val = 50 ∨ i.val = 51 ∨ i.val = 52 ∨ i.val = 53 ∨ i.val = 54 ∨
      i.val = 55 ∨ i.val = 56 ∨ i.val = 57 ∨ i.val = 58 ∨ i.val = 59 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact hk esN h (hy.regs_n.trans hx.regs_n.symm)
  · exact hk esMCap h (hy.regs_mCap.trans hx.regs_mCap.symm)
  · exact hk esCapD h (hy.regs_capD.trans hx.regs_capD.symm)
  · exact hk esSrc h (hy.regs_src.trans hx.regs_src.symm)
  · exact hk esBase h (hy.regs_base.trans hx.regs_base.symm)
  · exact hk esFrontier h (hy.regs_frontier.trans hx.regs_frontier.symm)
  · exact hk esZeroP h (hy.regs_zeroP.trans hx.regs_zeroP.symm)
  · exact hk esOneP h (hy.regs_oneP.trans hx.regs_oneP.symm)
  · exact hk esDistBase h (hy.regs_distBase.trans hx.regs_distBase.symm)
  · exact hk esInHeadBase h (hy.regs_inHeadBase.trans hx.regs_inHeadBase.symm)
  · exact hk esInCurBase h (hy.regs_inCurBase.trans hx.regs_inCurBase.symm)
  · exact hk esOutHeadBase h (hy.regs_outHeadBase.trans hx.regs_outHeadBase.symm)
  · exact hk esSrcBase h (hy.regs_srcBase.trans hx.regs_srcBase.symm)
  · exact hk esDstBase h (hy.regs_dstBase.trans hx.regs_dstBase.symm)
  · exact hk esWtBase h (hy.regs_wtBase.trans hx.regs_wtBase.symm)
  · exact hk esActBase h (hy.regs_actBase.trans hx.regs_actBase.symm)
  · exact hk esInNextBase h (hy.regs_inNextBase.trans hx.regs_inNextBase.symm)
  · exact hk esOutNextBase h (hy.regs_outNextBase.trans hx.regs_outNextBase.symm)
private theorem esPot_inCur_update {n mCap capD base : ℕ} {x y : Data rES} (v₀ : Fin n)
    (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y +
      esInCredit * (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v₀)).length =
    evenShiloachPotential n mCap capD base x +
      esInCredit * (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v₀)).length := by
  have hv₀_lt := v₀.isLt
  have hsz : (y.comap fFib).regs FibonacciHeap.szReg = (x.comap fFib).regs FibonacciHeap.szReg :=
    hfib_r _
  have hpf : FibonacciHeap.potential (y.comap fFib) = FibonacciHeap.potential (x.comap fFib) :=
    FibonacciHeap.potential_supported fun j _ => hfib_r j
  have hd : esDistOf n base y = esDistOf n base x :=
    memSlice_eq fun a _ ha2 => hmem a (by omega)
  have hih : esInHeadOf n base y = esInHeadOf n base x :=
    memSlice_eq fun a _ ha2 => hmem a (by omega)
  have hoh : esOutHeadOf n base y = esOutHeadOf n base x :=
    memSlice_eq fun a ha1 _ => hmem a (by omega)
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hmem a (by omega)
  have hon : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    memSlice_eq fun a ha1 _ => hmem a (by omega)
  have hsum := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => 2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
      (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base x v)).length)
    (fun v => 2 * (walkList (esInNextOf n mCap base x) mCap (esInHeadOf n base x v)).length *
        (capD + 1 - esDistOf n base x v) +
      (walkList (esInNextOf n mCap base x) mCap (esInCurOf n base y v)).length)
    (Finset.mem_univ v₀)
    (fun v _ hv => by
      have hne : v.val ≠ v₀.val := fun h => hv (Fin.ext h)
      rw [show esInCurOf n base y v = esInCurOf n base x v from hmem _ (by omega)])
  have hmul := congrArg (esInCredit * ·) hsum
  simp only [Nat.mul_add] at hmul
  simp only [evenShiloachPotential, hx_lock, hy_lock, one_ne_zero, ↓reduceIte,
    hsz, hpf, hd, hih, hoh, hin, hon]
  omega
private theorem esPot_adv_inCur {n mCap capD w base : ℕ} {x y : Data rES}
    (_hb : y.Bounded w) (v₀ : Fin n) {e : Fin mCap} {rest : List (Fin mCap)}
    (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a)
    (hind_old : IndList (esInNextOf n mCap base x) (esInCurOf n base x v₀) (e :: rest))
    (hind_new : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x e) rest)
    (hcur_new : esInCurOf n base y v₀ = esInNextOf n mCap base x e) :
    evenShiloachPotential n mCap capD base y + esInCredit =
    evenShiloachPotential n mCap capD base x := by
  have hupd := esPot_inCur_update (mCap := mCap) (capD := capD) v₀ hx_lock hy_lock hfib_r hmem
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    funext fun e' => hmem _ (by have := e'.isLt; omega)
  rw [hind_old.walkList_mCap, hin, hcur_new, hind_new.walkList_mCap] at hupd
  simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hupd; omega
private theorem esAdvInCur_step {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x y : Data rES} (v₀ : Fin n) {e : Fin mCap}
    {rest : List (Fin mCap)}
    (hb : y.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i)
    (hlock_eq : y.regs esLocked = x.regs esLocked)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem : ∀ a, a ≠ base + (11 * n + 1) + v₀.val → y.mem a = x.mem a)
    (hind_old : IndList (esInNextOf n mCap base x) (esInCurOf n base x v₀) (e :: rest))
    (hind_new : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x e) rest)
    (hcur_new : esInCurOf n base y v₀ = esInNextOf n mCap base x e) :
    ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
    FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧
    evenShiloachPotential n mCap capD base y + esInCredit =
      evenShiloachPotential n mCap capD base x := by
  have hl1 := hlock_eq.trans hlock
  refine ⟨esBaseRegs_of_eq hbr hbr_eq, hl1, fibInv_of_es_mem_regs hb (fun j _ => hfib_r j)
    (fun a ha => hmem a (by
      simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)) hfib,
    esPot_adv_inCur (capD := capD) hb v₀ hlock hl1 hfib_r hmem hind_old hind_new hcur_new⟩
private theorem esBounded_of_fib {n capD w base : ℕ} {qS : IndexedMinPQ.State n}
    {x y : Data rES} (hb : x.Bounded w)
    (hy_fib : FibonacciHeap.FibInv n capD w base qS (y.comap fFib))
    (hy_regs : ∀ j ∉ Set.range fFib, y.regs j = x.regs j) : y.Bounded w :=
  ⟨fun i => by
    by_cases hi : i ∈ Set.range fFib
    · obtain ⟨j, rfl⟩ := hi; exact hy_fib.left.left j
    · rw [hy_regs i hi]; exact hb.left i, hy_fib.left.right⟩
private theorem esState_of_step {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x y : Data rES}
    (hb : y.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → y.regs i = x.regs i)
    (hlock_eq : y.regs esLocked = x.regs esLocked)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmem_fib : ∀ a, a < base + (9 * n + 1) → y.mem a = x.mem a) :
    ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
    FibonacciHeap.FibInv n capD w base qS (y.comap fFib) :=
  ⟨esBaseRegs_of_eq hbr hbr_eq, hlock_eq.trans hlock,
    fibInv_of_es_mem_regs hb (fun j _ => hfib_r j)
      (fun a ha => hmem_fib a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)) hfib⟩
private theorem esPot_fib_delta {n mCap capD w base : ℕ} {qS₁ qS₂ : IndexedMinPQ.State n}
    {x y : Data rES} (hx_lock : x.regs esLocked = 1) (hy_lock : y.regs esLocked = 1)
    (hfib1 : FibonacciHeap.FibInv n capD w base qS₁ (x.comap fFib))
    (hfib2 : FibonacciHeap.FibInv n capD w base qS₂ (y.comap fFib))
    (hmem : ∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base y + FibonacciHeap.potential (x.comap fFib) +
    esQueueCredit n * (IndexedMinPQ.dom qS₁).card =
    evenShiloachPotential n mCap capD base x + FibonacciHeap.potential (y.comap fFib) +
    esQueueCredit n * (IndexedMinPQ.dom qS₂).card := by
  obtain ⟨_, _, _, _, _, _, hsz1, _, _, _, _⟩ := hfib1.right.right
  obtain ⟨_, _, _, _, _, _, hsz2, _, _, _, _⟩ := hfib2.right.right
  dsimp only [FibonacciHeap.RawState.ofData] at hsz1 hsz2
  have hd : esDistOf n base y = esDistOf n base x := funext fun v => hmem _ (by omega)
  have hih : esInHeadOf n base y = esInHeadOf n base x := funext fun v => hmem _ (by omega)
  have hic : esInCurOf n base y = esInCurOf n base x := funext fun v => hmem _ (by omega)
  have hoh : esOutHeadOf n base y = esOutHeadOf n base x := funext fun v => hmem _ (by omega)
  have hin : esInNextOf n mCap base y = esInNextOf n mCap base x :=
    funext fun e => hmem _ (by omega)
  have hon : esOutNextOf n mCap base y = esOutNextOf n mCap base x :=
    funext fun e => hmem _ (by omega)
  simp only [evenShiloachPotential, hx_lock, hy_lock, one_ne_zero, ↓reduceIte,
    hsz1, hsz2, hd, hih, hic, hoh, hin, hon]
  omega
private theorem esCallIsEmpty_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) : ∃ y t, ExecWithin w (ram_exact[
    ⟪FibonacciHeap.code.callIsEmpty fFib esZeroP⟫; esT7 ← fibOutFlag]) x y t ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
    (∀ i : Fin rES, 42 ≤ i.val → i ≠ esT7 → y.regs i = x.regs i) ∧
    FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧
    (y.regs esT7 = 0 ↔ IndexedMinPQ.dom qS ≠ ∅) ∧
    (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + FibonacciHeap.potential (y.comap fFib) ≤ 16 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) :=
    hSpace.of_le (by unfold FibonacciHeap.space evenShiloachSpace; omega)
  obtain ⟨z, t₀, he, hne, hz_fib, hz_mod, hz_regs, hz_pot⟩ := FibonacciHeap.code.callIsEmpty_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) rfl rfl fFib_injective
    (zeroReg_c := esZeroP) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) hfib hbr.regs_zeroP
  have hz_bnd := esBounded_of_fib hb hz_fib hz_regs
  let y := z.set esT7 (z.regs fibOutFlag)
  have hcopy : ExecWithin w (ram_exact[esT7 ← fibOutFlag] : Code .exact rES) z y 1 :=
    (Exec.op (by simp [Op.eval, y])).within
  have hy_bnd : y.Bounded w := ⟨fun i => by
    by_cases hi : i = esT7
    · subst hi
      simp only [y, Data.set_regs_self]
      exact hz_bnd.left fibOutFlag
    · simp only [y, Data.set_regs_of_ne hi]
      exact hz_bnd.left i, hz_bnd.right⟩
  have hy_regs (i : Fin rES) (h42 : 42 ≤ i.val) (hne7 : i ≠ esT7) : y.regs i = x.regs i :=
    (Data.set_regs_of_ne hne7 _).trans (hz_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj)
  have hpf : FibonacciHeap.potential (y.comap fFib) = FibonacciHeap.potential (z.comap fFib) :=
    FibonacciHeap.potential_supported fun j _ => set_regs_fFib (by decide) j
  simp only [FibonacciHeap.charge, FibonacciHeap.tEmpty] at hz_pot
  exact ⟨y, t₀ + 1, he.seq hcopy, hy_bnd, esBaseRegs_of_eq hbr
      (fun i h1 h2 => hy_regs i h1 (fun h => by rw [h] at h2; exact absurd h2 (by decide))),
    hy_regs, fibInv_of_es_mem_regs (x := z) hy_bnd (fun j _ => set_regs_fFib (by decide) j)
      (fun _ _ => rfl) hz_fib,
    by
      rw [show y.regs esT7 = z.regs fibOutFlag from Data.set_regs_self ..]
      exact hne,
    fun a ha => esMem_eq_of_fib hz_mod ha, esModifies_fib hz_mod, by omega⟩
private theorem esCallGetKey_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES} (vReg : Fin rES) (hv42 : 42 ≤ vReg.val)
    (v : Fin n) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hv_reg : x.regs vReg = v.val) (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) :
    ∃ y t, ExecWithin w (FibonacciHeap.code.callGetKey fFib esZeroP esOneP vReg) x y t ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
    (∀ i : Fin rES, 42 ≤ i.val → y.regs i = x.regs i) ∧
    FibonacciHeap.FibInv n capD w base qS (y.comap fFib) ∧ (y.regs fibOutFlag = 0 ↔ qS v = none) ∧
    (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + FibonacciHeap.potential (y.comap fFib) ≤ 20 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) :=
    hSpace.of_le (by unfold FibonacciHeap.space evenShiloachSpace; omega)
  obtain ⟨y, t, he, hdec, hy_fib, hy_mod, hy_regs, hy_pot⟩ := FibonacciHeap.code.callGetKey_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) (FibonacciHeap.space_lower n) hSfib
    rfl rfl fFib_injective (zeroReg_c := esZeroP) (oneReg_c := esOneP) (vReg_c := vReg)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j hv42 hj) v hfib hbr.regs_zeroP hbr.regs_oneP hv_reg
  have hy_bnd := esBounded_of_fib hb hy_fib hy_regs
  have hiff : y.regs fibOutFlag = 0 ↔ qS v = none := by
    simp only [PQCode.decode, FibonacciHeap.code, Data.comap, Function.comp_apply] at hdec
    constructor
    · intro h0
      have h0' : y.regs (fFib FibonacciHeap.outFlag) = 0 := h0
      simp only [h0', ↓reduceIte, Option.some.injEq] at hdec
      exact hdec.symm
    · intro hnone
      by_contra hne
      have hne' : y.regs (fFib FibonacciHeap.outFlag) ≠ 0 := hne
      simp only [hne', ↓reduceIte, hnone, Option.some.injEq] at hdec
      cases hdec
  simp only [FibonacciHeap.charge, FibonacciHeap.tGet] at hy_pot
  exact ⟨y, t, he, hy_bnd, esBaseRegs_of_not_range_fFib hbr hy_regs,
    fun i h42 => hy_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj, hy_fib, hiff,
    fun a ha => esMem_eq_of_fib hy_mod ha, esModifies_fib hy_mod, by omega⟩
private theorem esCallInsert_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES} (vReg kReg : Fin rES)
    (hv42 : 42 ≤ vReg.val) (hk42 : 42 ≤ kReg.val) (v : Fin n) (k : ℕ)
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hv_reg : x.regs vReg = v.val) (hk_reg : x.regs kReg = k)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib))
    (hnone : qS v = none) (hk : k ≤ capD) :
    ∃ y t, ExecWithin w (FibonacciHeap.code.callInsert fFib esZeroP esOneP vReg kReg) x y t ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧
    (∀ i : Fin rES, 42 ≤ i.val → y.regs i = x.regs i) ∧
    FibonacciHeap.FibInv n capD w base (Function.update qS v (some k)) (y.comap fFib) ∧
    (IndexedMinPQ.dom (Function.update qS v (some k))).card = (IndexedMinPQ.dom qS).card + 1 ∧
    (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + FibonacciHeap.potential (y.comap fFib) ≤ 135 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) :=
    hSpace.of_le (by unfold FibonacciHeap.space evenShiloachSpace; omega)
  obtain ⟨y, t, he, hy_fib, hy_mod, hy_regs, hy_pot⟩ := FibonacciHeap.code.callInsert_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib) (FibonacciHeap.space_lower n) hSfib
    hKfib rfl fFib_injective (zeroReg_c := esZeroP) (oneReg_c := esOneP)
    (vReg_c := vReg) (kReg_c := kReg)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j (by decide) hj)
    (fun ⟨j, hj⟩ => fFib_ne_of_ge j hv42 hj) (fun ⟨j, hj⟩ => fFib_ne_of_ge j hk42 hj)
    hfib ⟨hnone, hk⟩ hbr.regs_zeroP hbr.regs_oneP hv_reg hk_reg
  have hy_bnd := esBounded_of_fib hb hy_fib hy_regs
  have hdom : (IndexedMinPQ.dom (Function.update qS v (some k))).card =
      (IndexedMinPQ.dom qS).card + 1 := by
    have hnm : v ∉ IndexedMinPQ.dom qS := IndexedMinPQ.notMem_dom_iff.mpr hnone
    rw [IndexedMinPQ.dom_insert, Finset.card_insert_of_notMem hnm]
  simp only [FibonacciHeap.charge, FibonacciHeap.tIns] at hy_pot
  exact ⟨y, t, he, hy_bnd, esBaseRegs_of_not_range_fFib hbr hy_regs,
    fun i h42 => hy_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj, hy_fib, hdom,
    fun a ha => esMem_eq_of_fib hy_mod ha, esModifies_fib hy_mod, by omega⟩
private theorem esCallExtractMin_step {n mCap capD w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap)) (hKfib : Fits w capD)
    {qS : IndexedMinPQ.State n} {x : Data rES}
    (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base qS (x.comap fFib)) (hne : IndexedMinPQ.dom qS ≠ ∅) :
    ∃ (y : Data rES) (t : ℕ) (x₀ : Fin n) (d₀ : ℕ), ExecWithin w (ram_exact[
    ⟪FibonacciHeap.code.callExtractMin fFib esOneP⟫; esT0 ← fibOutV; esT2 ← fibOutK]) x y t ∧
    IndexedMinPQ.findMin qS = some (x₀, d₀) ∧ qS x₀ = some d₀ ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esT0 = x₀.val ∧ y.regs esT2 = d₀ ∧
    (∀ i : Fin rES, 42 ≤ i.val → i ≠ esT0 → i ≠ esT2 → y.regs i = x.regs i) ∧
    FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (y.comap fFib) ∧
    (IndexedMinPQ.dom (Function.update qS x₀ none)).card + 1 = (IndexedMinPQ.dom qS).card ∧
    (∀ a, base + (9 * n + 1) ≤ a → y.mem a = x.mem a) ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + FibonacciHeap.potential (y.comap fFib) ≤
    420 * (Nat.log 2 (max n 2) + 1) + 3 + FibonacciHeap.potential (x.comap fFib) := by
  have hSfib : Fits w (base + FibonacciHeap.space n) :=
    hSpace.of_le (by unfold FibonacciHeap.space evenShiloachSpace; omega)
  obtain ⟨z, t₀, he, hdec, hz_fib, hz_mod, hz_regs, hz_pot⟩ :=
    FibonacciHeap.code.callExtractMin_exec
    (FibonacciHeap.impl (n := n) (K_max := capD) hSfib hKfib)
    (by change 1 ≤ FibonacciHeap.space n; unfold FibonacciHeap.space; omega)
    hSfib rfl rfl fFib_injective (oneReg_c := esOneP) hfib hbr.regs_oneP
  cases hfm : IndexedMinPQ.findMin qS with
  | none => exact absurd (IndexedMinPQ.findMin_eq_none_iff.mp hfm) hne
  | some p =>
    obtain ⟨x₀, d₀⟩ := p
    have hstep : (indexedMinPQSpec n capD).stepFn qS .extractMin =
        (Function.update qS x₀ none, some (x₀, d₀)) := by
      simp [indexedMinPQSpec, IndexedMinPQ.step, hfm]
    rw [hstep] at hdec hz_fib
    have hout : z.regs fibOutV = x₀.val ∧ z.regs fibOutK = d₀ := by
      simp only [PQCode.decode, FibonacciHeap.code, Data.comap, Function.comp_apply] at hdec
      by_cases h0 : z.regs (fFib FibonacciHeap.outFlag) = 0
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hdec
        cases hdec
      · simp only [h0, ↓reduceIte] at hdec
        by_cases hlt : z.regs (fFib FibonacciHeap.outV) < n
        · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hdec
          exact ⟨congrArg Fin.val hdec.left, hdec.right⟩
        · simp only [hlt, ↓reduceDIte] at hdec
          cases hdec
    have hz_bnd := esBounded_of_fib hb hz_fib hz_regs
    let y := (z.set esT0 x₀.val).set esT2 d₀
    have hcopy : ExecWithin w (ram_exact[esT0 ← fibOutV; esT2 ← fibOutK] : Code .exact rES)
        z y 2 := by
      refine WP.execWithin (by wram_exec [hout.left, hout.right, y]; rfl)
    have hy_bnd : y.Bounded w := ⟨fun i => by
      by_cases h2 : i = esT2
      · subst h2
        simp only [y, Data.set_regs_self]
        exact hout.right ▸ hz_bnd.left fibOutK
      · by_cases h0 : i = esT0
        · subst h0
          simp only [y, Data.set_regs_of_ne h2, Data.set_regs_self]
          exact hout.left ▸ hz_bnd.left fibOutV
        · simp only [y, Data.set_regs_of_ne h2, Data.set_regs_of_ne h0]
          exact hz_bnd.left i,
      hz_bnd.right⟩
    have hy_regs (i : Fin rES) (h42 : 42 ≤ i.val) (hn0 : i ≠ esT0) (hn2 : i ≠ esT2) :
        y.regs i = x.regs i :=
      (Data.set_regs_of_ne hn2 _).trans <| (Data.set_regs_of_ne hn0 _).trans <|
        hz_regs i fun ⟨j, hj⟩ => fFib_ne_of_ge j h42 hj
    have hdom : (IndexedMinPQ.dom (Function.update qS x₀ none)).card + 1 =
        (IndexedMinPQ.dom qS).card := by
      rw [IndexedMinPQ.dom_erase_update,
        Finset.card_erase_add_one (IndexedMinPQ.findMin_mem_dom hfm)]
    have hpf : FibonacciHeap.potential (y.comap fFib) = FibonacciHeap.potential (z.comap fFib) :=
      FibonacciHeap.potential_supported fun j _ => by
        simp (disch := decide) only [Data.comap, Function.comp_apply, y, set_regs_fFib]
    have hchg : FibonacciHeap.charge n qS .extractMin ≤ 420 * (Nat.log 2 (max n 2) + 1) := by
      have h1 := FibonacciHeap.charge_extractMin_le_tExt n qS
      have h2 := Nat.log_mono_right (b := 2) (le_max_left n 2)
      unfold FibonacciHeap.tExt at h1
      omega
    exact ⟨y, t₀ + 2, x₀, d₀, he.seq hcopy, rfl, IndexedMinPQ.findMin_eq_some_state hfm, hy_bnd,
      esBaseRegs_of_eq hbr (fun i h1 h2 => hy_regs i h1
        (fun h => by rw [h] at h2; exact absurd h2 (by decide))
        (fun h => by rw [h] at h2; exact absurd h2 (by decide))),
      by simp [y], by simp [y], hy_regs, fibInv_of_es_mem_regs (x := z) hy_bnd
        (fun j _ => by simp (disch := decide) only [y, set_regs_fFib]) (fun _ _ => rfl) hz_fib,
      hdom, fun a ha => esMem_eq_of_fib hz_mod ha, esModifies_fib hz_mod, by
        change t₀ + FibonacciHeap.potential (z.comap fFib) ≤
          1 + FibonacciHeap.charge n qS .extractMin + FibonacciHeap.potential (x.comap fFib)
          at hz_pot
        omega⟩

/-! ### Compact Even-Shiloach Outgoing Notification, Repair Loop, and Decremental Update Proofs -/
private structure ESNotifyInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x₀ : Fin n) (dist₀ : Fin n → ℕ)
    (remOut : List (Fin mCap)) (qState : IndexedMinPQ.State n) (z : Data rES) : Prop where
  bnd : z.Bounded w
  br : ESBaseRegs n mCap capD source base z
  lock : z.regs esLocked = 1
  t0 : z.regs esT0 = x₀.val
  fib : FibonacciHeap.FibInv n capD w base qState (z.comap fFib)
  graph : ESGraphInv n mCap WMax base s loaded inLists outLists z
  dist_eq : esDistOf n base z = dist₀
  dist_source : dist₀ s.source = 0
  dist_le : ∀ v : Fin n, dist₀ v ≤ capD + 1
  tri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
    dist₀ arc.dst ≤ dist₀ arc.src + arc.weight
  out_strict : ∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
    dist₀ arc.dst < dist₀ x₀ + arc.weight
  q_spec : ∀ v : Fin n, ∀ k : ℕ, qState v = some k → v ≠ s.source ∧ k = dist₀ v ∧ k ≤ capD
  x0_handled : x₀ = s.source ∨ qState x₀ ≠ none ∨ dist₀ x₀ = capD + 1
  rem_ind : IndList (esOutNextOf n mCap base z) (z.regs esT3) remOut
  rem_sub : ∀ e ∈ remOut, e ∈ outLists x₀
  cur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
    inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z) (esInCurOf n base z v) suf ∧
    (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
      dist₀ v < dist₀ arc.src + arc.weight) ∧
    (v ≠ s.source → qState v = none → dist₀ v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
        (dist₀ arc.src + arc.weight = dist₀ v ∨
         (e ∈ remOut ∧ arc.src = x₀ ∧ dist₀ arc.src + arc.weight = dist₀ v + 1)))
private theorem esNotifyInv_to_repairInv {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {qState : IndexedMinPQ.State n} {z : Data rES}
    (h : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ [] qState
    z) : ESRepairInv n mCap capD base s inLists qState z := by
  refine ⟨h.dist_eq ▸ h.dist_source, fun v => h.dist_eq ▸ h.dist_le v,
    fun e arc hopt => h.dist_eq ▸ h.tri e arc hopt, fun v k hq => h.dist_eq ▸ h.q_spec v k hq,
    fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := h.cur_split v
  refine ⟨pre, suf, hsp, hind, fun e he arc hopt => h.dist_eq ▸ hpre e he arc hopt,
    fun hvs hq hle => ?_⟩
  rw [h.dist_eq] at hle ⊢; obtain ⟨e, rest, arc, hsuf, hopt, hdisj⟩ := hpar hvs hq hle
  rcases hdisj with htight | ⟨hm, _⟩
  · exact ⟨e, rest, arc, hsuf, hopt, htight⟩
  · cases hm
private def ESRepairStepPost (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x : Data rES) (slack : ℕ)
    (y : Data rES) (qS' : IndexedMinPQ.State n) (t : ℕ) : Prop :=
  y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
  FibonacciHeap.FibInv n capD w base qS' (y.comap fFib) ∧
  ESGraphInv n mCap WMax base s loaded inLists outLists y ∧
  ESRepairInv n mCap capD base s inLists qS' y ∧
  Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
  t + evenShiloachPotential n mCap capD base y ≤ evenShiloachPotential n mCap capD base x + slack

private theorem ESNotifyInv.skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {t₁ : ℕ} (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (ht₁ : t₁ ≤ 20) (hb1 : z₁.Bounded w) (hm1 : z₁.mem = z.mem)
    (hbr1 : ESBaseRegs n mCap capD source base z₁) (hl1 : z₁.regs esLocked = 1)
    (ht01 : z₁.regs esT0 = x₀.val) (ht31 : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfib1 : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j))
    (hno : ∀ v : Fin n, v ≠ s.source → qS v = none → dist₀ v ≤ capD →
      ∀ arc, s.edges e = some arc → esInCurOf n base z v = e.val + 1 → False) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hreg_p : ∀ i : Fin rES, esInputReg i = false → z₁.regs i = z.regs i := fun i hi => by
    by_cases h42 : i.val < 42
    · exact hfib1 ⟨i.val, h42⟩
    · have hi2 : i.val ≤ 60 := by
        simp [esInputReg] at hi
        omega
      by_cases h60 : i.val = 60
      · exact (show i = esLocked from Fin.ext h60) ▸ (hl1.trans hN.lock.symm)
      · exact esBaseRegs_regs_eq hN.br hbr1 (by omega) (by omega)
  have hp1 := evenShiloachPotential_supported (n := n) (mCap := mCap) (capD := capD)
    (base := base) hreg_p (fun a _ => congrFun hm1 a)
  refine ⟨qS, ⟨hb1, hbr1, hl1, ht01, fibInv_of_es_mem_regs (x := z) hb1
      (fun j _ => hfib1 j) (fun a _ => congrFun hm1 a) hN.fib,
    esGraph_of_fib (fun a _ => congrFun hm1 a) hN.graph,
    (funext fun v => congrFun hm1 _).trans hN.dist_eq,
    hN.dist_source, hN.dist_le, hN.tri, hN.out_strict, hN.q_spec, hN.x0_handled,
    by
      rw [show esOutNextOf n mCap base z₁ = esOutNextOf n mCap base z from
        funext fun e' => congrFun hm1 _, ht31]
      exact hind_rest,
    fun e' he' => hN.rem_sub e' (List.mem_cons_of_mem e he'), fun v => ?_⟩,
    hm1 ▸ Modifies.refl _ _, by rw [hp1]; unfold esOutCredit esQueueCredit; omega⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hN.cur_split v
  refine ⟨pre, suf, hsp, by
      rw [show esInNextOf n mCap base z₁ = esInNextOf n mCap base z from
          funext fun e' => congrFun hm1 _,
        show esInCurOf n base z₁ v = esInCurOf n base z v from congrFun hm1 _]
      exact hind,
    hpre, fun hvs hq hle => ?_⟩
  obtain ⟨e', rest', arc', hsuf, hopt', hdisj⟩ := hpar hvs hq hle
  refine ⟨e', rest', arc', hsuf, hopt', hdisj.imp id fun ⟨hm', hsrc', hpl⟩ => ?_⟩
  rcases List.mem_cons.mp hm' with rfl | hr'
  · rw [hsuf] at hind
    have hce : esInCurOf n base z v = e'.val + 1 := by
      generalize hcv : esInCurOf n base z v = cv at hind
      cases hind
      rfl
    exact absurd hce (hno v hvs hq hle arc' hopt')
  · exact ⟨hr', hsrc', hpl⟩

private theorem ESNotifyInv.advanceCur {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS qS₁ : IndexedMinPQ.State n} {z z₁ : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hb1 : z₁.Bounded w) (hbr1 : ESBaseRegs n mCap capD source base z₁)
    (hl1 : z₁.regs esLocked = 1) (ht01 : z₁.regs esT0 = x₀.val)
    (ht31 : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfib1 : FibonacciHeap.FibInv n capD w base qS₁ (z₁.comap fFib))
    (hm1 : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc.dst.val → z₁.mem a = z.mem a)
    (hc1 : esInCurOf n base z₁ arc.dst = esInNextOf n mCap base z e)
    (hq1 : ∀ v k, qS₁ v = some k → v ≠ s.source ∧ k = dist₀ v ∧ k ≤ capD)
    (hmono : ∀ v, qS v ≠ none → qS₁ v ≠ none)
    (hyq : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS₁ arc.dst ≠ none) :
    ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      restOut qS₁ z₁ := by
  have hy_lt := arc.dst.isLt
  have hinn1 : esInNextOf n mCap base z₁ = esInNextOf n mCap base z :=
    memSlice_eq fun a h1 _ => hm1 a (by omega) (by omega)
  have houtn1 : esOutNextOf n mCap base z₁ = esOutNextOf n mCap base z :=
    memSlice_eq fun a h1 _ => hm1 a (by omega) (by omega)
  have hdist1 : esDistOf n base z₁ = dist₀ :=
    (memSlice_eq fun a h1 h2 => hm1 a h1 (by omega)).trans hN.dist_eq
  refine ⟨hb1, hbr1, hl1, ht01, hfib1, esGraph_of_non_dist_cur
      (fun a h1 h2 => hm1 a (by omega) (by rcases h2 with h2 | h2 <;> omega)) hN.graph,
    hdist1, hN.dist_source, hN.dist_le, hN.tri, hN.out_strict, hq1,
    hN.x0_handled.imp id (fun h => h.imp (hmono x₀) id),
    houtn1.symm ▸ ht31.symm ▸ hind_rest,
    fun e' he' => hN.rem_sub e' (List.mem_cons_of_mem e he'), fun v => ?_⟩
  by_cases hvy : v = arc.dst
  · subst hvy
    refine ⟨pre_y ++ [e], rest_y, by simp [hsp_y], hinn1.symm ▸ hc1.symm ▸ hind_rest_y,
      fun e' he' arc' hopt' => ?_, fun hvs hq hle => absurd hq (hyq hvs hle)⟩
    rcases List.mem_append.mp he' with h1 | h2
    · exact hpre_y e' h1 arc' hopt'
    · simp only [List.mem_singleton] at h2
      subst e'
      rw [hopt, Option.some.injEq] at hopt'
      subst hopt'
      rw [show arc.src = x₀ from
        Fin.ext (hsrc_e.symm.trans ((hN.graph.out_mem x₀ e).mp he_out).right)]
      exact hN.out_strict e he_out arc hopt
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hN.cur_split v
    have hne_v : v.val ≠ arc.dst.val := fun h => hvy (Fin.ext h)
    refine ⟨pre, suf, hsp, by
        rw [hinn1, show esInCurOf n base z₁ v = esInCurOf n base z v from
          hm1 _ (by omega) (by omega)]
        exact hind,
      hpre, fun hvs hq1v hle => ?_⟩
    have hq0 : qS v = none := by
      cases hqv : qS v with
      | none => rfl
      | some _ => exact absurd hq1v (hmono v (by simp [hqv]))
    obtain ⟨e', rest', arc', hsuf, hopt', hdisj⟩ := hpar hvs hq0 hle
    refine ⟨e', rest', arc', hsuf, hopt', hdisj.imp id fun ⟨hm', hsrc', hpl⟩ => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hr'
    · have : e' ∈ inLists v := by
        rw [hsp, hsuf]
        simp
      exact absurd (Fin.ext (((hN.graph.in_mem v e').mp this).right.symm.trans hdst_e)) hvy
    · exact ⟨hr', hsrc', hpl⟩

private theorem esNotifyBody_finish {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS qS₁ : IndexedMinPQ.State n}
    {z z_m : Data rES} {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)} {t_m t_g : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hbm : z_m.Bounded w) (hbrm : ESBaseRegs n mCap capD source base z_m)
    (hlm : z_m.regs esLocked = 1)
    (hm_t0 : z_m.regs esT0 = x₀.val) (hm_t4 : z_m.regs esT4 = e.val)
    (hm_outn : z_m.mem (base + (13 * n + 1) + 5 * mCap + e.val) = esOutNextOf n mCap base z e)
    (hfibm : FibonacciHeap.FibInv n capD w base qS₁ (z_m.comap fFib))
    (hmm : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc.dst.val →
      z_m.mem a = z.mem a)
    (hmcur : esInCurOf n base z_m arc.dst = esInNextOf n mCap base z e)
    (hqs1 : ∀ v k, qS₁ v = some k → v ≠ s.source ∧ k = dist₀ v ∧ k ≤ capD)
    (hmono : ∀ v, qS v ≠ none → qS₁ v ≠ none)
    (hne : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS₁ arc.dst ≠ none)
    (hmodm : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z_m.mem)
    (hpm : t_m + t_g + 28 + evenShiloachPotential n mCap capD base z_m ≤
      evenShiloachPotential n mCap capD base z + esOutCredit n) :
    ∃ z₁ t_f, ExecWithin w (ram_exact[ esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]) z_m z₁ t_f ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t_f + t_m + t_g + 26 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have he_lt := e.isLt
  refine WP.bounded hbm ?_
  wram_exec [hbrm.regs_outNextBase, hm_t4, hm_outn]
  · intro hby
    have hpe : evenShiloachPotential n mCap capD base
        ((z_m.set esT1 (base + (13 * n + 1) + 5 * mCap + e.val)).set
          esT3 (esOutNextOf n mCap base z e)) =
        evenShiloachPotential n mCap capD base z_m :=
      evenShiloachPotential_supported
        (fun i hi => by simp (disch := first | decide | exact hi) only [esSet_regs_of_gt])
        (fun _ _ => rfl)
    exact ⟨hN.advanceCur he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hby
        (esBaseRegs_of_eq hbrm (fun i _ _ => by wram_simp)) (by wram_simp [hlm])
        (by wram_simp [hm_t0]) (by wram_simp)
        (fibInv_of_es_mem_regs (x := z_m) hby
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfibm)
        hmm hmcur hqs1 hmono hne,
      hmodm, by
        rw [hpe]
        omega⟩

private theorem esNotifyBody_skipInsert {n mCap capD w base : ℕ} {source : Fin n}
    {qS : IndexedMinPQ.State n} {x₀ : Fin n} {e : Fin mCap} {z_g : Data rES}
    (hbg : z_g.Bounded w) (hbrg : ESBaseRegs n mCap capD source base z_g)
    (hlg : z_g.regs esLocked = 1) (ht0 : z_g.regs esT0 = x₀.val) (ht4 : z_g.regs esT4 = e.val)
    (hfibg : FibonacciHeap.FibInv n capD w base qS (z_g.comap fFib))
    (hfne : z_g.regs fibOutFlag ≠ 0) :
    ∃ z_m t_m, ExecWithin w (ram_exact[ esT7 ← fibOutFlag;
      if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
      else [ esT1 ← esZeroP ] ]) z_g z_m t_m ∧ t_m ≤ 4 ∧ z_m.Bounded w ∧ z_m.mem = z_g.mem ∧
      ESBaseRegs n mCap capD source base z_m ∧ z_m.regs esLocked = 1 ∧
      z_m.regs esT0 = x₀.val ∧ z_m.regs esT4 = e.val ∧
      FibonacciHeap.FibInv n capD w base qS (z_m.comap fFib) ∧
      evenShiloachPotential n mCap capD base z_m = evenShiloachPotential n mCap capD base z_g := by
  refine WP.bounded hbg ?_
  wram_exec [hbrg.regs_zeroP, hfne]
  · intro hby
    exact ⟨by omega, hby, rfl, esBaseRegs_of_eq hbrg (fun i _ _ => by wram_simp),
      by wram_simp [hlg], by wram_simp [ht0], by wram_simp [ht4],
      fibInv_of_es_mem_regs (x := z_g) hby
        (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfibg,
      evenShiloachPotential_supported
        (fun i hi => by simp (disch := first | decide | exact hi) only [esSet_regs_of_gt])
        (fun _ _ => rfl)⟩

private theorem esNotifyBody_enqueue {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z_a : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (hysrc : arc.dst ≠ s.source) (hdy_cap : dist₀ arc.dst < capD + 1)
    (hba : z_a.Bounded w) (hbr_a : ESBaseRegs n mCap capD source base z_a)
    (hl_a : z_a.regs esLocked = 1)
    (hfib_a : FibonacciHeap.FibInv n capD w base qS (z_a.comap fFib))
    (hdrop : evenShiloachPotential n mCap capD base z_a + esInCredit =
      evenShiloachPotential n mCap capD base z)
    (ha_t0 : z_a.regs esT0 = x₀.val) (ha_t4 : z_a.regs esT4 = e.val)
    (ha_t5 : z_a.regs esT5 = arc.dst.val) (ha_t6 : z_a.regs esT6 = dist₀ arc.dst)
    (ha_cur : esInCurOf n base z_a arc.dst = esInNextOf n mCap base z e)
    (ha_mem : ∀ a, a ≠ base + (11 * n + 1) + arc.dst.val → z_a.mem a = z.mem a) :
    ∃ z_g t_g z_m t_m z₁ t_f qS₁,
      ExecWithin w (FibonacciHeap.code.callGetKey fFib esZeroP esOneP esT5) z_a z_g t_g ∧
      ExecWithin w (ram_exact[
        esT7 ← fibOutFlag;
        if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
        else [ esT1 ← esZeroP ] ]) z_g z_m t_m ∧
      ExecWithin w (ram_exact[ esT1 ← esOutNextBase + esT4; esT3 ← *esT1 ]) z_m z₁ t_f ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t_f + t_m + t_g + 26 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  have he_lt := e.isLt
  have hy_lt := arc.dst.isLt
  obtain ⟨z_g, t_g, hg_ex, hbg, hbrg, hrg, hfibg, hflag_iff, hmg, hmodg, hpotg⟩ :=
    esCallGetKey_step hSpace hKfib esT5 (by decide) arc.dst hba hbr_a ha_t5 hfib_a
  have hlg : z_g.regs esLocked = 1 := (hrg esLocked (by decide)).trans hl_a
  have hpg_d := esPot_fib_delta (mCap := mCap) hl_a hlg hfib_a hfibg hmg
  have hg_outn : z_g.mem (base + (13 * n + 1) + 5 * mCap + e.val) = esOutNextOf n mCap base z e :=
    (hmg _ (by omega)).trans (ha_mem _ (by omega))
  have hmod_za : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z_a.mem :=
    fun a ha => ha_mem a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      omega)
  cases hqy : qS arc.dst with
  | none =>
    have hf0 : z_g.regs fibOutFlag = 0 := hflag_iff.mpr hqy
    have hbg2 : (z_g.set esT7 0).Bounded w := by
      wram_bounded
      exact hVal.of_le (by omega)
    have hbrg2 : ESBaseRegs n mCap capD source base (z_g.set esT7 0) :=
      esBaseRegs_of_eq hbrg (fun i _ _ => by wram_simp)
    have hfibg2 : FibonacciHeap.FibInv n capD w base qS ((z_g.set esT7 0).comap fFib) :=
      fibInv_of_es_mem_regs (x := z_g) hbg2 (fun j _ => set_regs_fFib (by decide) j)
        (fun _ _ => rfl) hfibg
    obtain ⟨z_i, t_i, hi_ex, hbi, hbri, hri, hfibi, hdomi, hmi, hmodi, hpoti⟩ :=
      esCallInsert_step hSpace hKfib esT5 esT6 (by decide) (by decide) arc.dst (dist₀ arc.dst)
        hbg2 hbrg2 (by wram_simp [(hrg esT5 (by decide)).trans ha_t5])
        (by wram_simp [(hrg esT6 (by decide)).trans ha_t6]) hfibg2 hqy (by omega)
    have hli : z_i.regs esLocked = 1 := (hri esLocked (by decide)).trans (by wram_simp [hlg])
    have hpi_d := esPot_fib_delta (mCap := mCap) hlg hli hfibg hfibi hmi
    have hpf2 : FibonacciHeap.potential ((z_g.set esT7 0).comap fFib) =
        FibonacciHeap.potential (z_g.comap fFib) :=
      FibonacciHeap.potential_supported fun j _ => set_regs_fFib (by decide) j
    have hm_ex : ExecWithin w (ram_exact[ esT7 ← fibOutFlag;
        if esT7 = esZeroP then [ ⟪FibonacciHeap.code.callInsert fFib esZeroP esOneP esT5 esT6⟫ ]
        else [ esT1 ← esZeroP ] ]) z_g z_i (t_i + 2) := by
      have hcopy : ExecWithin w (Code.op (B := .exact) (Op.copy esT7 fibOutFlag)) z_g
          (z_g.set esT7 0) 1 := ⟨1, le_rfl, hf0 ▸ Exec.op (B := .exact) (by simp [Op.eval_copy])⟩
      exact (hcopy.seq (ExecWithin.branch_pos
        (by simp [Cond.holds_eq, hbrg2.regs_zeroP]) hi_ex)).mono (by omega)
    obtain ⟨z₁, t_f, hf_ex, hN₁, hmod₁, hp₁⟩ := esNotifyBody_finish (t_m := t_i + 2) (t_g := t_g)
      hSpace hN he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hbi hbri hli
      ((hri esT0 (by decide)).trans (by wram_simp [(hrg esT0 (by decide)).trans ha_t0]))
      ((hri esT4 (by decide)).trans (by wram_simp [(hrg esT4 (by decide)).trans ha_t4]))
      ((hmi _ (by omega)).trans hg_outn) hfibi
      (fun a h1 h2 => (hmi a h1).trans ((hmg a h1).trans (ha_mem a h2)))
      ((hmi _ (by omega)).trans ((hmg _ (by omega)).trans ha_cur))
      (fun v k hqv => by
        by_cases hv : v = arc.dst
        · subst hv
          simp only [Function.update_self, Option.some.injEq] at hqv
          exact ⟨hysrc, hqv.symm, by omega⟩
        · simp only [Function.update_of_ne hv] at hqv
          exact hN.q_spec v k hqv)
      (fun v hv => by
        by_cases hv' : v = arc.dst
        · subst hv'
          simp [Function.update_self]
        · simpa [Function.update_of_ne hv'] using hv)
      (fun _ _ => by simp [Function.update_self])
      (esModifies_trans hmod_za (esModifies_trans hmodg hmodi))
      (by
        rw [hdomi, Nat.mul_add, Nat.mul_one] at hpi_d
        unfold esOutCredit
        omega)
    exact ⟨z_g, t_g, z_i, t_i + 2, z₁, t_f, _, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩
  | some ky =>
    have hfne : z_g.regs fibOutFlag ≠ 0 := fun h0 => by
      rw [hflag_iff.mp h0] at hqy
      cases hqy
    obtain ⟨z_m, t_m, hm_ex, htm, hbm, hmm, hbrm, hlm, hm_t0, hm_t4, hfibm, hpm⟩ :=
      esNotifyBody_skipInsert hbg hbrg hlg ((hrg esT0 (by decide)).trans ha_t0)
        ((hrg esT4 (by decide)).trans ha_t4) hfibg hfne
    obtain ⟨z₁, t_f, hf_ex, hN₁, hmod₁, hp₁⟩ := esNotifyBody_finish (t_m := t_m) (t_g := t_g)
      hSpace hN he_out hind_rest hopt hsrc_e hdst_e hsp_y hind_rest_y hpre_y hbm hbrm hlm hm_t0
      hm_t4 (hmm.symm ▸ hg_outn) hfibm
      (fun a h1 h2 => (congrFun hmm a).trans ((hmg a h1).trans (ha_mem a h2)))
      ((congrFun hmm _).trans ((hmg _ (by omega)).trans ha_cur))
      hN.q_spec (fun _ h => h) (fun _ _ => by simp [hqy])
      (hmm.symm ▸ esModifies_trans hmod_za hmodg)
      (by
        rw [hpm]
        unfold esOutCredit esQueueCredit
        omega)
    exact ⟨z_g, t_g, z_m, t_m, z₁, t_f, qS, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩

private theorem esNotifyBody_advNoQ {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {arc : WeightedArc n} {pre_y rest_y : List (Fin mCap)} {t₁ : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hsp_y' : inLists arc.dst = pre_y ++ e :: rest_y)
    (hind_y : IndList (esInNextOf n mCap base z) (esInCurOf n base z arc.dst) (e :: rest_y))
    (hind_rest_y : IndList (esInNextOf n mCap base z) (esInNextOf n mCap base z e) rest_y)
    (hpre_y : ∀ e' ∈ pre_y, ∀ arc' : WeightedArc n, s.edges e' = some arc' →
      dist₀ arc.dst < dist₀ arc'.src + arc'.weight)
    (ht₁ : t₁ ≤ 30) (hby : z₁.Bounded w)
    (hbr_e : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = z.regs i)
    (hl_e : z₁.regs esLocked = z.regs esLocked) (ht0_e : z₁.regs esT0 = x₀.val)
    (ht3_e : z₁.regs esT3 = esOutNextOf n mCap base z e)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j))
    (hm_e : ∀ a, a ≠ base + (11 * n + 1) + arc.dst.val → z₁.mem a = z.mem a)
    (hc_e : esInCurOf n base z₁ arc.dst = esInNextOf n mCap base z e)
    (hnoq : arc.dst ≠ s.source → dist₀ arc.dst ≤ capD → qS arc.dst ≠ none) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀
      dist₀ restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hy_lt := arc.dst.isLt
  obtain ⟨hbr1, hl1, hfib1⟩ := esState_of_step hby hN.br hN.lock hN.fib hbr_e hl_e
    hfr (fun a ha => hm_e a (by omega))
  have hdrop := esPot_adv_inCur (capD := capD) hby arc.dst hN.lock hl1 hfr hm_e hind_y
    hind_rest_y hc_e
  exact ⟨qS, hN.advanceCur he_out hind_rest hopt hsrc_e hdst_e hsp_y' hind_rest_y hpre_y
    hby hbr1 hl1 ht0_e ht3_e hfib1 (fun a _ ha => hm_e a ha) hc_e hN.q_spec
    (fun _ h => h) hnoq,
    fun a ha => hm_e a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega),
    by
      unfold esOutCredit esQueueCredit
      omega⟩

private theorem esNotifyBody_advance_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z : Data rES}
    {arc : WeightedArc n}
    (hsrc_s : s.source = source)
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (ht3v : z.regs esT3 = e.val + 1) (he_out : e ∈ outLists x₀)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hopt : s.edges e = some arc)
    (hact1 : esActOf n mCap base z e = 1) (hsrc_e : esSrcOf n mCap base z e = arc.src.val)
    (hdst_e : esDstOf n mCap base z e = arc.dst.val)
    (hyx0 : arc.dst ≠ x₀) (hcur_eq : esInCurOf n base z arc.dst = e.val + 1) :
    WP w esNotifyBody z fun z₁ T₁ =>
      ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
          restOut qS₁ z₁ ∧
        Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
        T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
          evenShiloachPotential n mCap capD base z + esOutCredit n := by
  let yv := arc.dst
  have he_lt := e.isLt
  have hy_lt := yv.isLt
  have hyx0_v : yv.val ≠ x₀.val := Fin.val_ne_of_ne hyx0
  have hact1' : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := hact1
  have hdst_e' : z.mem (base + (13 * n + 1) + mCap + e.val) = yv.val := hdst_e
  obtain ⟨pre_y, suf_y, hsp_y, hind_y, hpre_y, _⟩ := hN.cur_split yv
  obtain ⟨rest_y, hsuf_y_eq, hind_rest_y⟩ := hind_y.cons_of_head_eq_succ hcur_eq
  have hsp_y' : inLists yv = pre_y ++ e :: rest_y := hsuf_y_eq ▸ hsp_y
  have hcur_mem : z.mem (base + (11 * n + 1) + yv.val) = e.val + 1 := hcur_eq
  have hdy_eq : z.mem (base + (9 * n + 1) + yv.val) = dist₀ yv := congrFun hN.dist_eq yv
  have hsrc_v : source.val = s.source.val := by rw [hsrc_s]
  have hadvNoQ {z₁ : Data rES} {t : ℕ} (ht : t ≤ 30) (hby : z₁.Bounded w)
      (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = z.regs i)
      (hl_eq : z₁.regs esLocked = z.regs esLocked) (ht0_eq : z₁.regs esT0 = x₀.val)
      (ht3_eq : z₁.regs esT3 = esOutNextOf n mCap base z e)
      (hfib_r : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j))
      (hmem_o : ∀ a, a ≠ base + (11 * n + 1) + yv.val → z₁.mem a = z.mem a)
      (hcur_upd : esInCurOf n base z₁ yv = esInNextOf n mCap base z e)
      (hnoq : yv ≠ s.source → dist₀ yv ≤ capD → qS yv ≠ none) :
      ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
          restOut qS₁ z₁ ∧
        Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
        t + 2 + evenShiloachPotential n mCap capD base z₁ ≤
          evenShiloachPotential n mCap capD base z + esOutCredit n :=
    esNotifyBody_advNoQ hN he_out hind_rest hopt hsrc_e hdst_e hsp_y' (hsuf_y_eq ▸ hind_y)
      hind_rest_y hpre_y ht hby hbr_eq hl_eq ht0_eq ht3_eq hfib_r hmem_o hcur_upd hnoq
  refine WP.bounded hN.bnd ?_
  by_cases hysrc : yv = s.source
  · have hysrc_v : yv.val = source.val := by rw [hysrc, hsrc_s]
    have hcur_src : z.mem (base + (11 * n + 1) + source.val) = e.val + 1 := hysrc_v ▸ hcur_mem
    wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
      hN.br.regs_dstBase, hN.br.regs_inCurBase, hN.br.regs_inNextBase,
      hN.br.regs_outNextBase, hN.br.regs_src, ht3v, hN.t0, hact1', hdst_e',
      hyx0_v, hcur_mem, hcur_src, hysrc_v]
    · intro hby
      exact hadvNoQ (by omega) hby (fun i _ _ => by wram_simp) (by wram_simp) (by wram_simp [hN.t0])
        (by simp only [esOutNextOf]; wram_simp)
        (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
        (fun a ha => by wram_simp [hysrc_v]) (by simp only [esInCurOf, esInNextOf]; wram_simp)
        (fun h _ => absurd hysrc h)
  · have hysrc_v : yv.val ≠ source.val := fun h => hysrc (Fin.ext (h.trans hsrc_v))
    by_cases hdy_cap : dist₀ yv < capD + 1
    · wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
        hN.br.regs_dstBase, hN.br.regs_inCurBase, hN.br.regs_inNextBase,
        hN.br.regs_src, hN.br.regs_distBase, hN.br.regs_capD, ht3v, hN.t0,
        hact1', hdst_e', hyx0_v, hcur_mem, hysrc_v, hdy_eq, hdy_cap]
      · refine WP.name fun z_a hz_a => ?_
        have hba : z_a.Bounded w := by
          subst hz_a
          have := hN.bnd
          wram_bounded
          all_goals first
            | exact hSpace.of_le (by unfold evenShiloachSpace; omega)
            | exact hVal.of_le (by omega)
        subst hz_a
        obtain ⟨hbr_a, hl_a, hfib_a, hdrop⟩ := esAdvInCur_step yv hba hN.br hN.lock hN.fib
          (fun i _ _ => by wram_simp) (by wram_simp)
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp) (hsuf_y_eq ▸ hind_y) hind_rest_y
          (by simp only [esInCurOf, esInNextOf]; wram_simp)
        obtain ⟨z_g, t_g, z_m, t_m, z₁, t_f, qS₁, hg_ex, hm_ex, hf_ex, hN₁, hmod₁, hp₁⟩ :=
          esNotifyBody_enqueue hSpace hVal hN he_out hind_rest hopt hsrc_e hdst_e
            hsp_y' hind_rest_y hpre_y hysrc hdy_cap hba hbr_a hl_a hfib_a hdrop
            (by wram_simp [hN.t0]) (by wram_simp) (by wram_simp [yv]) (by wram_simp [yv, hdy_eq])
            (by simp only [esInCurOf, esInNextOf]; wram_simp) (fun a ha => by wram_simp)
        exact WP.of_execWithin hg_ex (WP.of_execWithin hm_ex (WP.of_execWithin hf_ex fun _ =>
          ⟨qS₁, hN₁, hmod₁, by omega⟩))
    · wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
        hN.br.regs_dstBase, hN.br.regs_inCurBase, hN.br.regs_inNextBase,
        hN.br.regs_outNextBase, hN.br.regs_src, hN.br.regs_distBase,
        hN.br.regs_capD, ht3v, hN.t0, hact1', hdst_e', hyx0_v, hcur_mem, hysrc_v,
        hdy_eq, hdy_cap]
      · intro hby
        exact hadvNoQ (by omega) hby (fun i _ _ => by wram_simp) (by wram_simp)
          (by wram_simp [hN.t0]) (by simp only [esOutNextOf]; wram_simp)
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp) (by simp only [esInCurOf, esInNextOf]; wram_simp)
          (fun _ hle => absurd (Nat.lt_succ_of_le hle) hdy_cap)

private theorem esNotifyBody_skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z z₁ : Data rES}
    {t : ℕ}
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z)
    (hind_rest : IndList (esOutNextOf n mCap base z) (esOutNextOf n mCap base z e) restOut)
    (hby : z₁.Bounded w)
    (hno : ∀ v, v ≠ s.source → qS v = none → dist₀ v ≤ capD →
      ∀ arc, s.edges e = some arc → esInCurOf n base z v = e.val + 1 → False)
    (ht : t ≤ 20 := by omega) (hm : z₁.mem = z.mem := by rfl)
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = z.regs i := by
      exact fun i _ _ => by wram_simp)
    (hl_eq : z₁.regs esLocked = 1 := by wram_simp [hN.lock])
    (ht0_eq : z₁.regs esT0 = x₀.val := by wram_simp [hN.t0])
    (ht3_eq : z₁.regs esT3 = esOutNextOf n mCap base z e := by wram_simp [esOutNextOf])
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = z.regs (fFib j) := by
      exact fun j => by simp (disch := decide) only [set_regs_fFib]) :
    ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      t + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n :=
  hN.skip hind_rest ht hby hm (esBaseRegs_of_eq hN.br hbr_eq) hl_eq ht0_eq ht3_eq hfib_r hno

private theorem esNotifyBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {e : Fin mCap} {restOut : List (Fin mCap)} {qS : IndexedMinPQ.State n} {z : Data rES}
    (hsrc_s : s.source = source)
    (hN : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
      (e :: restOut) qS z) :
    ∃ z₁ qS₁ T₁, ExecWithin w esNotifyBody z z₁ T₁ ∧
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        restOut qS₁ z₁ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
      T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
        evenShiloachPotential n mCap capD base z + esOutCredit n := by
  have hri := hN.rem_ind
  generalize ht3v : z.regs esT3 = t3v at hri
  cases hri with
  | cons _ hind_rest =>
    have he_out : e ∈ outLists x₀ := hN.rem_sub e (List.mem_cons_self ..)
    have he_lt := e.isLt
    have hx₀_lt := x₀.isLt
    have hm_e := hN.graph.edges_match e
    suffices hwp : WP w esNotifyBody z fun z₁ T₁ =>
        ∃ qS₁, ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
            restOut qS₁ z₁ ∧
          Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z₁.mem ∧
          T₁ + 2 + evenShiloachPotential n mCap capD base z₁ ≤
            evenShiloachPotential n mCap capD base z + esOutCredit n by
      obtain ⟨z₁, T₁, he₁, qS₁, hN₁, hm₁, hp₁⟩ := hwp
      exact ⟨z₁, qS₁, T₁, he₁, hN₁, hm₁, hp₁⟩
    cases hopt : s.edges e with
    | none =>
      rw [hopt] at hm_e
      refine WP.bounded hN.bnd ?_
      wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
        hN.br.regs_outNextBase, ht3v,
        show z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 0 from hm_e]
      · exact fun hby => esNotifyBody_skip hN hind_rest hby
          (fun _ _ _ _ _ h' _ => by rw [hopt] at h'; cases h')
    | some arc =>
      rw [hopt] at hm_e
      obtain ⟨_, hact1, hsrc_e, hdst_e, _⟩ := hm_e
      let yv := arc.dst
      have hy_lt := yv.isLt
      have hact1' : z.mem (base + (13 * n + 1) + 3 * mCap + e.val) = 1 := hact1
      have hdst_e' : z.mem (base + (13 * n + 1) + mCap + e.val) = yv.val := hdst_e
      have hcur_is_yv : ∀ v, esInCurOf n base z v = e.val + 1 → v = yv := fun v hcur => by
        obtain ⟨pre, suf, hsp, hind, _, _⟩ := hN.cur_split v
        obtain ⟨_, hsuf, _⟩ := hind.cons_of_head_eq_succ hcur
        have hmem_v : e ∈ inLists v := by
          rw [hsp, hsuf]
          simp
        exact Fin.ext (((hN.graph.in_mem v e).mp hmem_v).right.symm.trans hdst_e)
      by_cases hyx0 : yv = x₀
      · refine WP.bounded hN.bnd ?_
        wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
          hN.br.regs_dstBase, hN.br.regs_outNextBase, ht3v, hN.t0, hact1', hdst_e', hyx0]
        · exact fun hby => esNotifyBody_skip hN hind_rest hby (fun v hvs hq hle _ _ hcur => by
            have hv_eq : v = x₀ := (hcur_is_yv v hcur).trans hyx0
            subst hv_eq
            rcases hN.x0_handled with h1 | h2 | h3
            · exact hvs h1
            · exact h2 hq
            · omega)
      · by_cases hcur_eq : esInCurOf n base z yv = e.val + 1
        · exact esNotifyBody_advance_step hSpace hVal hsrc_s hN ht3v he_out hind_rest hopt
            hact1 hsrc_e hdst_e hyx0 hcur_eq
        · have hyx0_v : yv.val ≠ x₀.val := Fin.val_ne_of_ne hyx0
          refine WP.bounded hN.bnd ?_
          wram_exec [esNotifyBody, hN.br.regs_oneP, hN.br.regs_zeroP, hN.br.regs_actBase,
            hN.br.regs_dstBase, hN.br.regs_inCurBase, hN.br.regs_outNextBase, ht3v, hN.t0,
            hact1', hdst_e', hyx0_v,
            show z.mem (base + (11 * n + 1) + yv.val) ≠ e.val + 1 from hcur_eq]
          · exact fun hby => esNotifyBody_skip hN hind_rest hby
              (fun v _ _ _ _ _ hcur => hcur_eq (hcur_is_yv v hcur ▸ hcur))

private theorem esNotifyOutCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x₀ : Fin n} {dist₀ : Fin n → ℕ}
    {qState : IndexedMinPQ.State n} {x : Data rES}
    (hsrc_s : s.source = source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (ht0 : x.regs esT0 = x₀.val)
    (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hdist_eq : esDistOf n base x = dist₀) (hdist_src : dist₀ s.source = 0)
    (hdist_le : ∀ v : Fin n, dist₀ v ≤ capD + 1)
    (htri : ∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
    dist₀ arc.dst ≤ dist₀ arc.src + arc.weight)
    (hout_strict : ∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
    dist₀ arc.dst < dist₀ x₀ + arc.weight)
    (hq_spec : ∀ v : Fin n, ∀ k : ℕ, qState v = some k → v ≠ s.source ∧ k = dist₀ v ∧ k ≤ capD)
    (hx0_h : x₀ = s.source ∨ qState x₀ ≠ none ∨ dist₀ x₀ = capD + 1)
    (hcur_split : ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
    inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base x) (esInCurOf n base x v) suf ∧
    (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
    dist₀ v < dist₀ arc.src + arc.weight) ∧ (v ≠ s.source → qState v = none → dist₀ v ≤ capD →
    ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧ (dist₀ arc.src + arc.weight = dist₀ v ∨
    (e ∈ outLists x₀ ∧ arc.src = x₀ ∧ dist₀ arc.src + arc.weight = dist₀ v + 1)))) :
    ∃ y qState' t, ExecWithin w esNotifyOutCode x y t ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
    FibonacciHeap.FibInv n capD w base qState' (y.comap fFib) ∧
    ESGraphInv n mCap WMax base s loaded inLists outLists y ∧
    ESRepairInv n mCap capD base s inLists qState' y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + evenShiloachPotential n mCap capD base y ≤
    evenShiloachPotential n mCap capD base x + esOutCredit n * (outLists x₀).length + 6 := by
  have hx₀_lt := x₀.isLt
  have hloop_aux : ∀ (remOut : List (Fin mCap)) (qS : IndexedMinPQ.State n) (z : Data rES),
      ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ remOut qS z →
      ∃ z' qS' T', ExecWithin w (.loop (.lt esZeroP esT3) esNotifyBody) z z' T' ∧
        ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀ [] qS' z' ∧
        Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z.mem z'.mem ∧
        T' + evenShiloachPotential n mCap capD base z' ≤
          evenShiloachPotential n mCap capD base z + esOutCredit n * remOut.length + 2 := by
    intro remOut
    induction remOut with
    | nil =>
      intro qS z hN
      have hri := hN.rem_ind
      generalize ht3v : z.regs esT3 = t3v at hri
      have h0 : t3v = 0 := by cases hri; rfl
      exact ⟨z, qS, 2, .loop_exit (by simp [Cond.holds_lt, hN.br.regs_zeroP, ht3v, h0]),
        hN, Modifies.refl _ _, by omega⟩
    | cons e restOut ih =>
      intro qS z hN
      have hri := hN.rem_ind
      generalize ht3v : z.regs esT3 = t3v at hri
      have hc : (Cond.lt esZeroP esT3).Holds z := by
        cases hri
        simp only [Cond.holds_lt, hN.br.regs_zeroP, ht3v]
        omega
      obtain ⟨z₁, qS₁, T₁, hb_ex, hN₁, hm₁, hp₁⟩ := esNotifyBody_step hSpace hVal hsrc_s hN
      obtain ⟨z', qS', T₂, hr_ex, hN', hm₂, hp₂⟩ := ih qS₁ z₁ hN₁
      refine ⟨z', qS', T₁ + T₂ + 2, .loop_iter hc hb_ex hr_ex, hN', esModifies_trans hm₁ hm₂, ?_⟩
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at *
      omega
  suffices hwp_init : WP w esNotifyOutCode x fun y t =>
      ∃ qState', ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists x
        (esOutCredit n * (outLists x₀).length + 6) y qState' t by
    obtain ⟨y, t, he, qS', hy⟩ := hwp_init
    exact ⟨y, qS', t, he, hy⟩
  refine WP.bounded hb ?_
  wram_exec [esNotifyOutCode, hbr.regs_outHeadBase, ht0]
  · refine WP.name fun x₁ hx₁ => ?_
    have hbx₁ : x₁.Bounded w := by
      subst hx₁
      wram_bounded
      exact hSpace.of_le (by unfold evenShiloachSpace; omega)
    have hx₁_N : ESNotifyInv n mCap capD WMax w base source s loaded inLists outLists x₀ dist₀
        (outLists x₀) qState x₁ := by
      subst hx₁
      exact ⟨hbx₁, esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp), by wram_simp [hlock],
        by wram_simp [ht0], fibInv_of_es_mem_regs (x := x) hbx₁
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfib,
        esGraph_of_fib (x := x) (fun _ _ => rfl) hG, hdist_eq, hdist_src, hdist_le, htri,
        hout_strict, hq_spec, hx0_h, by wram_simp [esOutHeadOf]; exact hG.out_ind x₀,
        fun _ h => h, hcur_split⟩
    obtain ⟨y, qS', T_l, hl_ex, hNy, hmod, hpot_l⟩ := hloop_aux (outLists x₀) qState x₁ hx₁_N
    have hpx₁ : evenShiloachPotential n mCap capD base x₁ =
        evenShiloachPotential n mCap capD base x :=
      evenShiloachPotential_supported (fun i hi => by
        subst hx₁
        simp (disch := first | decide | exact hi) only [esSet_regs_of_gt])
        (fun _ _ => by subst hx₁; rfl)
    refine WP.of_execWithin hl_ex fun _ =>
      ⟨qS', hNy.bnd, hNy.br, hNy.lock, hNy.fib, hNy.graph, esNotifyInv_to_repairInv hNy,
        by subst hx₁; exact hmod, by omega⟩

private theorem esPot_incDist {n mCap capD WMax w base : ℕ} {s : DecrementalSSSPState n mCap}
    {loaded : Finset (Fin mCap)} {inLists outLists : Fin n → List (Fin mCap)}
    {qS₁ : IndexedMinPQ.State n} {z₃ z₄ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_le : d₀ ≤ capD)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₄_l : z₄.regs esLocked = 1)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base qS₁ (z₃.comap fFib))
    (hz₄_fib : FibonacciHeap.FibInv n capD w base qS₁ (z₄.comap fFib))
    (hz₄_fib_r : ∀ j : Fin FibonacciHeap.rFib, z₄.regs (fFib j) = z₃.regs (fFib j))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₄_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₄)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hdx3 : esDistOf n base z₃ x₀ = d₀) (hdx4 : esDistOf n base z₄ x₀ = d₀ + 1)
    (hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z₃) x₀ (d₀ + 1))
    (hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) []) :
    evenShiloachPotential n mCap capD base z₄ + esVertCredit n +
      esOutCredit n * (outLists x₀).length ≤ evenShiloachPotential n mCap capD base z₃ := by
  have hx₀_lt := x₀.isLt
  have h1 := esPotential_eq_locked hz₄_l hz₄_fib hz₄_G.in_ind hz₄_G.out_ind
  have h2 := esPotential_eq_locked hz₃_l1 hz₃_fib hz₃_G.in_ind hz₃_G.out_ind
  have hpf : FibonacciHeap.potential (z₄.comap fFib) = FibonacciHeap.potential (z₃.comap fFib) :=
    FibonacciHeap.potential_supported fun j _ => hz₄_fib_r j
  have hn43 : esInNextOf n mCap base z₄ = esInNextOf n mCap base z₃ :=
    memSlice_eq fun a h1 _ => hz₄_mem a (by omega) (by omega)
  have hvert := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => capD + 1 - esDistOf n base z₃ v) (fun v => capD + 1 - esDistOf n base z₄ v)
    (Finset.mem_univ x₀) (fun v _ hv => by rw [hz₄_dist]; simp [hv])
  have hout := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => (outLists v).length * (capD + 1 - esDistOf n base z₃ v))
    (fun v => (outLists v).length * (capD + 1 - esDistOf n base z₄ v))
    (Finset.mem_univ x₀) (fun v _ hv => by rw [hz₄_dist]; simp [hv])
  have hin := finset_sum_update_eq (Finset.univ : Finset (Fin n))
    (fun v => 2 * (inLists v).length * (capD + 1 - esDistOf n base z₃ v) +
      (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ v)).length)
    (fun v => 2 * (inLists v).length * (capD + 1 - esDistOf n base z₄ v) +
      (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ v)).length)
    (Finset.mem_univ x₀) (fun v _ hv => by rw [hz₄_dist, hz₄_cur]; simp [hv])
  have hw0 : (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ x₀)).length = 0 := by
    rw [hind_nil.walkList_mCap]
    rfl
  have hwn : (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ x₀)).length =
      (inLists x₀).length := by
    rw [hz₄_cur, Function.update_self, (hz₃_G.in_ind x₀).walkList_mCap]
  rw [hdx3, hdx4] at hvert hout hin
  rw [hw0, hwn] at hin
  have hsub : capD + 1 - d₀ = (capD + 1 - (d₀ + 1)) + 1 := by omega
  have hvo : (∑ v : Fin n, (capD + 1 - esDistOf n base z₄ v)) + 1 =
      ∑ v : Fin n, (capD + 1 - esDistOf n base z₃ v) := by omega
  have hoo : (∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base z₄ v)) +
      (outLists x₀).length =
      ∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base z₃ v) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hout
    omega
  have hio : ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base z₄ v) +
        (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₄ v)).length) ≤
      ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base z₃ v) +
        (walkList (esInNextOf n mCap base z₃) mCap (esInCurOf n base z₃ v)).length) := by
    rw [hsub, Nat.mul_add, Nat.mul_one] at hin
    omega
  rw [h1, h2, hpf, hn43]
  have hm1 := congrArg (esVertCredit n * ·) hvo
  have hm2 := congrArg (esOutCredit n * ·) hoo
  have hm3 := Nat.mul_le_mul_left esInCredit hio
  simp only [Nat.mul_add, Nat.mul_one] at hm1 hm2
  omega

private theorem esRepairInc_tri_out {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) :
    let dist_new := Function.update (esDistOf n base z) x₀ (d₀ + 1)
    (∀ (e : Fin mCap) (arc : WeightedArc n), s.edges e = some arc →
      dist_new arc.dst ≤ dist_new arc.src + arc.weight) ∧
    (∀ e ∈ outLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      dist_new arc.dst < dist_new x₀ + arc.weight) := by
  intro dist_new
  refine ⟨fun e arc hopt => ?_, fun e he arc hopt => ?_⟩
  · have hto := hzR.tri e arc hopt
    by_cases hd : arc.dst = x₀
    · rw [hd]
      simp only [dist_new, Function.update_self]
      have hm := hzG.edges_match e
      rw [hopt] at hm
      have hs := hpre_all e ((hzG.in_mem x₀ e).mpr ⟨hm.left, by rw [hm.right.right.right.left, hd]⟩)
        arc hopt
      by_cases hsr : arc.src = x₀
      · rw [hsr]
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hsr]
        omega
    · simp only [dist_new, Function.update_of_ne hd]
      by_cases hsr : arc.src = x₀
      · rw [hsr] at hto ⊢
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hsr]
        exact hto
  · have hm := hzG.edges_match e
    rw [hopt] at hm
    have hsx : arc.src = x₀ :=
      Fin.ext (hm.right.right.left.symm.trans ((hzG.out_mem x₀ e).mp he).right)
    have hwp : 0 < arc.weight := by
      have := (hzG.loaded_bounds e hm.left).right.right.left
      omega
    have hto := hzR.tri e arc hopt
    rw [hsx] at hto
    simp only [dist_new, Function.update_self]
    by_cases hd : arc.dst = x₀
    · rw [hd]
      simp only [Function.update_self]
      omega
    · simp only [Function.update_of_ne hd]
      omega

private theorem esRepairInc_cur_split {n mCap capD WMax base : ℕ}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS qS₅ : IndexedMinPQ.State n} {z z₃ z₄ z₅ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₂_mem : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hG5 : ESGraphInv n mCap WMax base s loaded inLists outLists z₅)
    (hm5 : ∀ a, base + (9 * n + 1) ≤ a → z₅.mem a = z₄.mem a)
    (hc5 : esInCurOf n base z₅ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hx05 : x₀ = s.source ∨ qS₅ x₀ ≠ none ∨
      Function.update (esDistOf n base z) x₀ (d₀ + 1) x₀ = capD + 1)
    (hqo5 : ∀ v, v ≠ x₀ → qS₅ v = Function.update qS x₀ none v) :
    let dist_new := Function.update (esDistOf n base z) x₀ (d₀ + 1)
    ∀ v : Fin n, ∃ pre suf : List (Fin mCap),
      inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z₅) (esInCurOf n base z₅ v) suf ∧
      (∀ e ∈ pre, ∀ arc : WeightedArc n, s.edges e = some arc →
        dist_new v < dist_new arc.src + arc.weight) ∧
      (v ≠ s.source → qS₅ v = none → dist_new v ≤ capD →
        ∃ e rest arc, suf = e :: rest ∧ s.edges e = some arc ∧
          (dist_new arc.src + arc.weight = dist_new v ∨
           (e ∈ outLists x₀ ∧ arc.src = x₀ ∧ dist_new arc.src + arc.weight = dist_new v + 1))) := by
  intro dist_new v
  have hx₀_lt := x₀.isLt
  have hmem3 (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a ≠ base + (11 * n + 1) + x₀.val) :
      z₃.mem a = z.mem a := (hz₂_mem a h1).resolve_right h2
  have hinn5 : esInNextOf n mCap base z₅ = esInNextOf n mCap base z :=
    memSlice_eq fun a h1 _ =>
      (hm5 a (by omega)).trans
        ((hz₄_mem a (by omega) (by omega)).trans (hmem3 a (by omega) (by omega)))
  by_cases hv : v = x₀
  · subst hv
    refine ⟨[], inLists v, by simp, ?_, by simp, fun hvs hq hle => ?_⟩
    · rw [hc5, Function.update_self,
        show esInHeadOf n base z₃ v = esInHeadOf n base z₅ v from
          ((hm5 _ (by omega)).trans (hz₄_mem _ (by omega) (by omega))).symm]
      exact hG5.in_ind v
    · rcases hx05 with h1 | h2 | h3
      · exact absurd h1 hvs
      · exact absurd hq h2
      · change dist_new v = capD + 1 at h3
        omega
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hzR.cur_split v
    have hne : v.val ≠ x₀.val := Fin.val_ne_of_ne hv
    have hcv : esInCurOf n base z₅ v = esInCurOf n base z v := by
      rw [hc5, Function.update_of_ne hv]
      exact hmem3 _ (by omega) (by omega)
    refine ⟨pre, suf, hsp, by rw [hinn5, hcv]; exact hind,
      fun e he arc hopt => by
        have ho := hpre e he arc hopt
        simp only [dist_new, Function.update_of_ne hv]
        by_cases hsr : arc.src = x₀
        · rw [hsr] at ho ⊢
          simp only [Function.update_self]
          omega
        · simp only [Function.update_of_ne hsr]
          exact ho,
      fun hvs hqv hle => ?_⟩
    have hq0 : qS v = none := by
      have h1 := hqo5 v hv
      rw [hqv, Function.update_of_ne hv] at h1
      exact h1.symm
    simp only [dist_new, Function.update_of_ne hv] at hle ⊢
    obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs hq0 hle
    refine ⟨e, rest, arc, hsuf, hopt, ?_⟩
    by_cases hsr : arc.src = x₀
    · right
      have hm := hzG.edges_match e
      rw [hopt] at hm
      have ho := (hzG.out_mem x₀ e).mpr ⟨hm.left, by rw [hm.right.right.left, hsr]⟩
      rw [hsr] at htight ⊢
      simp only [Function.update_self]
      exact ⟨ho, trivial, by omega⟩
    · left
      simp only [Function.update_of_ne hsr]
      exact htight

private theorem esRepairInc_notify_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS qS₅ : IndexedMinPQ.State n} {z z₃ z₄ z₅ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₂_mem : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hz₄_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₄)
    (hz₄_mem : ∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
      z₄.mem a = z₃.mem a)
    (hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1))
    (hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀))
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight)
    (hb5 : z₅.Bounded w) (hbr5 : ESBaseRegs n mCap capD source base z₅)
    (hl5 : z₅.regs esLocked = 1) (ht05 : z₅.regs esT0 = x₀.val)
    (hfib5 : FibonacciHeap.FibInv n capD w base qS₅ (z₅.comap fFib))
    (hm5 : ∀ a, base + (9 * n + 1) ≤ a → z₅.mem a = z₄.mem a)
    (hq5 : ∀ v k, qS₅ v = some k → v ≠ s.source ∧
      k = Function.update (esDistOf n base z) x₀ (d₀ + 1) v ∧ k ≤ capD)
    (hx05 : x₀ = s.source ∨ qS₅ x₀ ≠ none ∨
      Function.update (esDistOf n base z) x₀ (d₀ + 1) x₀ = capD + 1)
    (hqo5 : ∀ v, v ≠ x₀ → qS₅ v = Function.update qS x₀ none v)
    (hmod5 : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₄.mem z₅.mem) :
    ∃ z₆ qS₆ t₆, ExecWithin w esNotifyOutCode z₅ z₆ t₆ ∧
      z₆.Bounded w ∧ ESBaseRegs n mCap capD source base z₆ ∧ z₆.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS₆ (z₆.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z₆ ∧
      ESRepairInv n mCap capD base s inLists qS₆ z₆ ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₃.mem z₆.mem ∧
      t₆ + evenShiloachPotential n mCap capD base z₆ ≤
        evenShiloachPotential n mCap capD base z₅ + esOutCredit n * (outLists x₀).length + 6 := by
  let dist_new : Fin n → ℕ := Function.update (esDistOf n base z) x₀ (d₀ + 1)
  have hx₀_lt := x₀.isLt
  obtain ⟨htri_new, hout_str⟩ := esRepairInc_tri_out hd0_eq hzG hzR hpre_all
  have hG5 : ESGraphInv n mCap WMax base s loaded inLists outLists z₅ := esGraph_of_fib hm5 hz₄_G
  have hd5 : esDistOf n base z₅ = dist_new := (funext fun v => hm5 _ (by omega)).trans hz₄_dist
  have hc5 : esInCurOf n base z₅ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) :=
    (funext fun v => hm5 _ (by omega)).trans hz₄_cur
  have hcs5 := esRepairInc_cur_split hd0_eq hzG hzR hz₂_mem hz₄_mem hG5 hm5 hc5 hx05 hqo5
  obtain ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
    esNotifyOutCode_exec hSpace hVal hsrc_s hb5 hbr5 hl5 ht05 hfib5 hG5 hd5
      (by simp [dist_new, Function.update_of_ne (Ne.symm hx0_ne_src), hzR.dist_source])
      (fun v => by
        by_cases hv : v = x₀
        · subst hv
          simp [dist_new]
          omega
        · simp only [dist_new, Function.update_of_ne hv]
          exact hzR.dist_le v)
      htri_new hout_str hq5 hx05 hcs5
  have hmod34 : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint z₃.mem z₄.mem :=
    fun a ha => hz₄_mem a
      (by simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega)
      (by simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega)
  exact ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6,
    esModifies_trans hmod34 (esModifies_trans hmod5 hmod6), hpot6⟩

private theorem esRepairInc_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) []) :
    ∃ z₄ t₄, ExecWithin w esRepairInc z₃ z₄ t₄ ∧ t₄ ≤ 8 ∧ z₄.Bounded w ∧
      ESBaseRegs n mCap capD source base z₄ ∧ z₄.regs esLocked = 1 ∧
      z₄.regs esT0 = x₀.val ∧ z₄.regs esT2 = d₀ + 1 ∧ z₄.regs esT7 = capD + 1 ∧
      FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₄.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z₄ ∧
      (∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
        z₄.mem a = z₃.mem a) ∧
      esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1) ∧
      esInCurOf n base z₄ = Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) ∧
      evenShiloachPotential n mCap capD base z₄ + esVertCredit n +
        esOutCredit n * (outLists x₀).length ≤
      evenShiloachPotential n mCap capD base z₃ := by
  have hx₀_lt := x₀.isLt
  have hwp : WP w esRepairInc z₃ fun z₄ t₄ => t₄ ≤ 8 ∧ z₄.Bounded w ∧
      ESBaseRegs n mCap capD source base z₄ ∧ z₄.regs esLocked = 1 ∧
      z₄.regs esT0 = x₀.val ∧ z₄.regs esT2 = d₀ + 1 ∧ z₄.regs esT7 = capD + 1 ∧
      (∀ j : Fin FibonacciHeap.rFib, z₄.regs (fFib j) = z₃.regs (fFib j)) ∧
      (∀ a, a ≠ base + (9 * n + 1) + x₀.val → a ≠ base + (11 * n + 1) + x₀.val →
        z₄.mem a = z₃.mem a) ∧
      esDistOf n base z₄ x₀ = d₀ + 1 ∧
      esInCurOf n base z₄ x₀ = esInHeadOf n base z₃ x₀ := by
    refine WP.bounded hz₃_bnd ?_
    wram_exec [esRepairInc, hz₃_br.regs_oneP, hz₃_br.regs_distBase,
      hz₃_br.regs_inHeadBase, hz₃_br.regs_inCurBase, hz₃_br.regs_capD, hz₃_t0, hz₃_t2_eq]
    · intro hby
      exact ⟨le_rfl, hby, esBaseRegs_of_eq hz₃_br (fun i _ _ => by wram_simp),
        by wram_simp [hz₃_l1], by wram_simp [hz₃_t0], by wram_simp, by wram_simp,
        fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib],
        fun a h1 h2 => by wram_simp, by simp only [esDistOf]; wram_simp,
        by simp only [esInCurOf, esInHeadOf]; wram_simp⟩
  obtain ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7,
    hz₄_fib_r, hz₄_mem, hz₄_dx, hz₄_cx⟩ := hwp
  have hz₄_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₄.comap fFib) :=
    fibInv_of_es_mem_regs (x := z₃) hz₄_bnd (fun j _ => hz₄_fib_r j)
      (fun a ha => hz₄_mem a
        (by simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)
        (by simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega))
      hz₃_fib
  have hz₄_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₄ :=
    esGraph_of_non_dist_cur (fun a _ h2 => hz₄_mem a
      (by omega) (by rcases h2 with h2 | h2 <;> omega)) hz₃_G
  have hz₄_dist : esDistOf n base z₄ = Function.update (esDistOf n base z) x₀ (d₀ + 1) := by
    funext v
    by_cases hv : v = x₀
    · subst hv
      simp [hz₄_dx]
    · have hne : v.val ≠ x₀.val := Fin.val_ne_of_ne hv
      have := v.isLt
      simp only [Function.update_of_ne hv]
      exact (hz₄_mem _ (by omega) (by omega)).trans (congrFun hdist3 v)
  have hz₄_cur : esInCurOf n base z₄ =
      Function.update (esInCurOf n base z₃) x₀ (esInHeadOf n base z₃ x₀) := by
    funext v
    by_cases hv : v = x₀
    · subst hv
      simp [hz₄_cx]
    · have hne : v.val ≠ x₀.val := Fin.val_ne_of_ne hv
      have := v.isLt
      simp only [Function.update_of_ne hv]
      exact hz₄_mem _ (by omega) (by omega)
  have hz₄_pot := esPot_incDist hd0_le hz₃_l1 hz₄_l hz₃_fib hz₄_fib hz₄_fib_r hz₃_G hz₄_G
    hz₄_mem (by rw [hdist3, ← hd0_eq]) hz₄_dx (hdist3.symm ▸ hz₄_dist) hz₄_cur hind_nil
  exact ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7,
    hz₄_fib, hz₄_G, hz₄_mem, hz₄_dist, hz₄_cur, hz₄_pot⟩

private theorem esRepairBranch_inc_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (ht30 : z₃.regs esT3 = 0)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hind_nil : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) [])
    (hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight) :
    WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  refine WP.bounded hz₃_bnd ?_
  wram_exec [esRepairBranch, hz₃_br.regs_zeroP, ht30]
  · obtain ⟨z₄, t₄, hinc_ex, ht₄, hz₄_bnd, hz₄_br, hz₄_l, hz₄_t0, hz₄_t2, hz₄_t7,
      hz₄_fib, hz₄_G, hz₄_mem, hz₄_dist, hz₄_cur, hz₄_pot⟩ :=
      esRepairInc_step hSpace hVal hd0_eq hd0_le hz₃_bnd hz₃_br hz₃_l1 hz₃_t0 hz₃_t2_eq hz₃_fib
        hz₃_G hdist3 hind_nil
    refine WP.of_execWithin hinc_ex ?_
    wram_exec [hz₄_t2, hz₄_t7, hz₄_br.regs_zeroP]
    · obtain ⟨z₅, t₅, hi_ex, hb5, hbr5, hr5, hfib5, hdom5, hm5, hmod5, hpot5⟩ :=
        esCallInsert_step hSpace hKfib esT0 esT2 (by decide) (by decide) x₀ (d₀ + 1)
          hz₄_bnd hz₄_br hz₄_t0 hz₄_t2 hz₄_fib (by simp) (by omega)
      refine WP.of_execWithin hi_ex ?_
      have hl5 : z₅.regs esLocked = 1 := (hr5 esLocked (by decide)).trans hz₄_l
      have hpd5 := esPot_fib_delta (mCap := mCap) hz₄_l hl5 hz₄_fib hfib5 hm5
      obtain ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
        esRepairInc_notify_step hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_mem_z
          hz₄_G hz₄_mem hz₄_dist hz₄_cur hpre_all hb5 hbr5 hl5
          ((hr5 esT0 (by decide)).trans hz₄_t0) hfib5 hm5
          (fun v k hqv => by
            by_cases hv : v = x₀
            · subst hv
              simp only [Function.update_self, Option.some.injEq] at hqv
              exact ⟨hx0_ne_src, by simp [hqv], by omega⟩
            · simp only [Function.update_of_ne hv] at hqv
              obtain ⟨h1, h2, h3⟩ := hzR.q_spec v k hqv
              exact ⟨h1, by simp [hv, h2], h3⟩)
          (Or.inr (Or.inl (by simp))) (fun v hv => Function.update_of_ne hv _ _) hmod5
      refine WP.of_execWithin hnot_ex fun _ =>
        ⟨qS₆, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, ?_⟩
      rw [hdom5, Nat.mul_add, Nat.mul_one] at hpd5
      unfold esVertCredit at hz₄_pot
      omega
    · refine WP.name fun z₅ hz₅ => ?_
      subst hz₅
      have hb5 : (z₄.set esT1 0).Bounded w := by
        wram_bounded
        exact hVal.of_le (by omega)
      obtain ⟨hbr5, hl5, hfib5⟩ := esState_of_step hb5 hz₄_br hz₄_l hz₄_fib
        (fun i _ _ => by wram_simp) (by wram_simp)
        (fun j => set_regs_fFib (by decide) j) (fun _ _ => rfl)
      have hp5 : evenShiloachPotential n mCap capD base (z₄.set esT1 0) =
          evenShiloachPotential n mCap capD base z₄ :=
        evenShiloachPotential_supported (fun i hi =>
          Data.set_regs_of_ne (fun h => by subst h; simp [esInputReg] at hi) _)
          (fun _ _ => rfl)
      obtain ⟨z₆, qS₆, t₆, hnot_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
        esRepairInc_notify_step hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_mem_z
          hz₄_G hz₄_mem hz₄_dist hz₄_cur hpre_all hb5 hbr5 hl5 (by wram_simp [hz₄_t0])
          hfib5 (fun _ _ => rfl)
          (fun v k hqv => by
            by_cases hv : v = x₀
            · subst hv
              simp at hqv
            · simp only [Function.update_of_ne hv] at hqv
              obtain ⟨h1, h2, h3⟩ := hzR.q_spec v k hqv
              exact ⟨h1, by simp [hv, h2], h3⟩)
          (Or.inr (Or.inr (by simp; omega))) (fun _ _ => rfl) (Modifies.refl _ _)
      refine WP.of_execWithin hnot_ex fun _ =>
        ⟨qS₆, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, ?_⟩
      unfold esVertCredit at hz₄_pot
      omega

private theorem esRepairBranch_found_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n}
    {pre' suf' : List (Fin mCap)}
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1) (ht30 : z₃.regs esT3 ≠ 0)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hdist3 : esDistOf n base z₃ = esDistOf n base z)
    (hsp' : inLists x₀ = pre' ++ suf')
    (hind' : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) suf')
    (hpre' : ∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z₃ x₀ < esDistOf n base z₃ arc.src + arc.weight)
    (ht3_ne : ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
      esDistOf n base z₃ arc.src + arc.weight ≤ esDistOf n base z₃ x₀) :
    WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  let qS₁ := Function.update qS x₀ none
  have hmem3 (a : ℕ) (h1 : base + (9 * n + 1) ≤ a) (h2 : a ≠ base + (11 * n + 1) + x₀.val) :
      z₃.mem a = z.mem a := (hz₃_mem_z a h1).resolve_right h2
  refine WP.bounded hz₃_bnd ?_
  wram_exec [esRepairBranch, hz₃_br.regs_zeroP, ht30]
  · intro hby
    have hpe : evenShiloachPotential n mCap capD base (z₃.set esT1 0) =
        evenShiloachPotential n mCap capD base z₃ :=
      evenShiloachPotential_supported (fun i hi => esSet_regs_of_gt (by decide) hi)
        (fun _ _ => rfl)
    refine ⟨qS₁, hby, esBaseRegs_of_eq hz₃_br (fun i _ _ => by wram_simp),
      by wram_simp [hz₃_l1],
      fibInv_of_es_mem_regs (x := z₃) hby (fun j _ => set_regs_fFib (by decide) j)
        (fun _ _ => rfl) hz₃_fib,
      esGraph_of_fib (x := z₃) (fun _ _ => rfl) hz₃_G, ?_, Modifies.refl _ _,
      by rw [hpe]; omega⟩
    refine ⟨by change esDistOf n base z₃ s.source = 0; rw [hdist3]; exact hzR.dist_source,
      fun v => by change esDistOf n base z₃ v ≤ capD + 1; rw [hdist3]; exact hzR.dist_le v,
      fun e arc hopt => by
        change esDistOf n base z₃ arc.dst ≤ esDistOf n base z₃ arc.src + arc.weight
        rw [hdist3]
        exact hzR.tri e arc hopt,
      fun v k hqv => by
        change v ≠ s.source ∧ k = esDistOf n base z₃ v ∧ k ≤ capD
        rw [hdist3]
        by_cases hv : v = x₀
        · subst hv
          simp [qS₁] at hqv
        · simp only [qS₁, Function.update_of_ne hv] at hqv
          exact hzR.q_spec v k hqv,
      fun v => ?_⟩
    by_cases hv : v = x₀
    · subst hv
      refine ⟨pre', suf', hsp', hind', hpre', fun _ _ _ => ?_⟩
      obtain ⟨e, rest, arc, hsuf, hopt, hle⟩ := ht3_ne
      have hm := hzG.edges_match e
      rw [hopt] at hm
      have hdst : arc.dst = v := Fin.ext (hm.right.right.right.left.symm.trans
        ((hzG.in_mem v e).mp (by rw [hsp', hsuf]; simp)).right)
      have htri := hzR.tri e arc hopt
      rw [hdst] at htri
      rw [hdist3] at hle
      exact ⟨e, rest, arc, hsuf, hopt, by
        change esDistOf n base z₃ arc.src + arc.weight = esDistOf n base z₃ v
        rw [hdist3]
        omega⟩
    · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hzR.cur_split v
      have hne : v.val ≠ x₀.val := Fin.val_ne_of_ne hv
      have hcv : esInCurOf n base z₃ v = esInCurOf n base z v := hmem3 _ (by omega) (by omega)
      have hnv : esInNextOf n mCap base z₃ = esInNextOf n mCap base z :=
        memSlice_eq fun a h1 _ => hmem3 a (by omega) (by omega)
      refine ⟨pre, suf, hsp, by
          change IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ v) suf
          rw [hnv, hcv]
          exact hind,
        fun e he arc hopt => by
          change esDistOf n base z₃ v < esDistOf n base z₃ arc.src + arc.weight
          rw [hdist3]
          exact hpre e he arc hopt,
        fun hvs hq1 hle => by
          change esDistOf n base z₃ v ≤ capD at hle
          rw [hdist3] at hle
          simp only [qS₁, Function.update_of_ne hv] at hq1
          obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar hvs hq1 hle
          exact ⟨e, rest, arc, hsuf, hopt, by
            change esDistOf n base z₃ arc.src + arc.weight = esDistOf n base z₃ v
            rw [hdist3]
            exact htight⟩⟩

private theorem esRepairBranch_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {z z₃ : Data rES} {x₀ : Fin n} {d₀ : ℕ}
    {pre' suf' : List (Fin mCap)}
    (hsrc_s : s.source = source)
    (hx0_ne_src : x₀ ≠ s.source) (hd0_eq : d₀ = esDistOf n base z x₀) (hd0_le : d₀ ≤ capD)
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hz₃_bnd : z₃.Bounded w) (hz₃_br : ESBaseRegs n mCap capD source base z₃)
    (hz₃_l1 : z₃.regs esLocked = 1)
    (hz₃_t0 : z₃.regs esT0 = x₀.val) (hz₃_t2_eq : z₃.regs esT2 = d₀)
    (hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib))
    (hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃)
    (hz₃_mem_z : ∀ a, base + (9 * n + 1) ≤ a →
      z₃.mem a = z.mem a ∨ a = base + (11 * n + 1) + x₀.val)
    (hsp' : inLists x₀ = pre' ++ suf')
    (hind' : IndList (esInNextOf n mCap base z₃) (esInCurOf n base z₃ x₀) suf')
    (hpre' : ∀ e ∈ pre', ∀ arc : WeightedArc n, s.edges e = some arc →
      esDistOf n base z₃ x₀ < esDistOf n base z₃ arc.src + arc.weight)
    (ht3_0 : z₃.regs esT3 = 0 → suf' = [])
    (ht3_ne : z₃.regs esT3 ≠ 0 → ∃ e rest arc, suf' = e :: rest ∧ s.edges e = some arc ∧
      esDistOf n base z₃ arc.src + arc.weight ≤ esDistOf n base z₃ x₀) :
    ∃ z₆ qS₆ t_br, ExecWithin w esRepairBranch z₃ z₆ t_br ∧
      ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
  have hx₀_lt := x₀.isLt
  have hdist3 : esDistOf n base z₃ = esDistOf n base z :=
    memSlice_eq fun a h1 h2 => (hz₃_mem_z a h1).resolve_right (by omega)
  have hwp_br : WP w esRepairBranch z₃ fun z₆ t_br =>
      ∃ qS₆, ESRepairStepPost n mCap capD WMax w base source s loaded inLists outLists z₃ 20
        z₆ qS₆ t_br := by
    by_cases ht30 : z₃.regs esT3 = 0
    · have hsuf_nil : suf' = [] := ht3_0 ht30
      have hpre_all : ∀ e ∈ inLists x₀, ∀ arc : WeightedArc n, s.edges e = some arc →
          esDistOf n base z x₀ < esDistOf n base z arc.src + arc.weight := by
        have heq : pre' = inLists x₀ := by simpa [hsuf_nil] using hsp'.symm
        intro e he arc hopt
        simpa [hdist3] using hpre' e (heq.symm ▸ he) arc hopt
      exact esRepairBranch_inc_exec hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR
        hz₃_bnd hz₃_br hz₃_l1 hz₃_t0 hz₃_t2_eq ht30 hz₃_fib hz₃_G hz₃_mem_z hdist3
        (hsuf_nil ▸ hind') hpre_all
    · exact esRepairBranch_found_exec hzG hzR hz₃_bnd hz₃_br hz₃_l1 ht30 hz₃_fib hz₃_G
        hz₃_mem_z hdist3 hsp' hind' hpre' (ht3_ne ht30)
  obtain ⟨z₆, t_br, he_br, qS₆, rest⟩ := hwp_br
  exact ⟨z₆, qS₆, t_br, he_br, rest⟩

private theorem esRepairBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)}
    {qS : IndexedMinPQ.State n} {x z : Data rES}
    (hsrc_s : s.source = source)
    (hzb : z.Bounded w) (hzbr : ESBaseRegs n mCap capD source base z)
    (hzlock : z.regs esLocked = 1)
    (hzfib : FibonacciHeap.FibInv n capD w base qS (z.comap fFib))
    (hzG : ESGraphInv n mCap WMax base s loaded inLists outLists z)
    (hzR : ESRepairInv n mCap capD base s inLists qS z)
    (hdom_ne : IndexedMinPQ.dom qS ≠ ∅)
    (hzmod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem) :
    ∃ y' T' qS₆, ExecWithin w esRepairBody z y' T' ∧
      y'.Bounded w ∧ ESBaseRegs n mCap capD source base y' ∧ y'.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS₆ (y'.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists y' ∧
      ESRepairInv n mCap capD base s inLists qS₆ y' ∧
      (y'.regs esT7 = 0 ↔ IndexedMinPQ.dom qS₆ ≠ ∅) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y'.mem ∧
      T' + 2 + evenShiloachPotential n mCap capD base y' ≤
        evenShiloachPotential n mCap capD base z := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  obtain ⟨z₂, t_ext, x₀, d₀, hext_ex, _, hqS_x0, hz₂_bnd, hz₂_br, hz₂_t0, hz₂_t2, hz₂_regs,
    hz₂_fib, hdom_ext, hz₂_mem, hz₂_mod, hext_pot⟩ :=
    esCallExtractMin_step hSpace hKfib hzb hzbr hzfib hdom_ne
  obtain ⟨hx0_ne_src, hd0_eq, hd0_le⟩ := hzR.q_spec x₀ d₀ hqS_x0
  have hz₂_lock : z₂.regs esLocked = 1 :=
    (hz₂_regs esLocked (by decide) (by decide) (by decide)).trans hzlock
  have hz₂_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₂ :=
    esGraph_of_fib hz₂_mem hzG
  have hpz₂ := esPot_fib_delta (mCap := mCap) hzlock hz₂_lock hzfib hz₂_fib hz₂_mem
  have hdist2 : esDistOf n base z₂ = esDistOf n base z := funext fun v => hz₂_mem _ (by omega)
  obtain ⟨pre₀, suf₀, hsp₀, hind₀, hpre₀, _⟩ := hzR.cur_split x₀
  have hind2 : IndList (esInNextOf n mCap base z₂) (esInCurOf n base z₂ x₀) suf₀ := by
    rw [show esInNextOf n mCap base z₂ = esInNextOf n mCap base z from
        funext fun e => hz₂_mem _ (by omega),
      show esInCurOf n base z₂ x₀ = esInCurOf n base z x₀ from hz₂_mem _ (by omega)]
    exact hind₀
  obtain ⟨z₃, t_sc, pre', suf', hsc_ex, hz₃_bnd, hz₃_br, hz₃_lock, hz₃_t0, hz₃_t2, hz₃_t3,
    hz₃_fib_r, hz₃_mem, hsp', hind', _, hsc_pot, hpre', ht3_0, ht3_ne⟩ :=
    esScanInCurCode_exec hVal x₀ hz₂_bnd hz₂_br hz₂_G
      (fun v => hdist2 ▸ hzR.dist_le v) hz₂_t0 (by rw [hz₂_t2, hdist2, hd0_eq]) hsp₀
      hind2 (fun e he arc hopt => hdist2 ▸ hpre₀ e he arc hopt)
  have hz₃_l1 : z₃.regs esLocked = 1 := hz₃_lock.trans hz₂_lock
  have hz₃_fib : FibonacciHeap.FibInv n capD w base (Function.update qS x₀ none) (z₃.comap fFib) :=
    fibInv_of_es_mem_regs (x := z₂) hz₃_bnd (fun j _ => hz₃_fib_r j)
      (fun a ha => hz₃_mem a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)) hz₂_fib
  have hz₃_G : ESGraphInv n mCap WMax base s loaded inLists outLists z₃ :=
    esGraph_of_non_dist_cur (fun a _ h2 => hz₃_mem a (by
      have := x₀.isLt; rcases h2 with h2 | h2 <;> omega)) hz₂_G
  have hpot3 : t_sc + evenShiloachPotential n mCap capD base z₃ ≤
      28 + evenShiloachPotential n mCap capD base z₂ := by
    have hupd := esPot_inCur_update (mCap := mCap) (capD := capD) x₀ hz₂_lock hz₃_l1 hz₃_fib_r
      hz₃_mem
    rw [hind2.walkList_mCap, hind'.walkList_mCap] at hupd
    omega
  have hz₃_mod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z₃.mem :=
    esModifies_trans hzmod (esModifies_trans hz₂_mod (fun a ha => hz₃_mem a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha
      have := x₀.isLt; omega)))
  obtain ⟨z₆, qS₆, t_br, hbr_ex, hb6, hbr6, hl6, hfib6, hG6, hR6, hmod6, hpot6⟩ :=
    esRepairBranch_exec hSpace hVal hsrc_s hx0_ne_src hd0_eq hd0_le hzG hzR hz₃_bnd hz₃_br
      hz₃_l1 hz₃_t0 (hz₃_t2.trans (by rw [hdist2, ← hd0_eq])) hz₃_fib hz₃_G
      (fun a ha => by
        by_cases hne : a = base + (11 * n + 1) + x₀.val
        · exact Or.inr hne
        · exact Or.inl ((hz₃_mem a hne).trans (hz₂_mem a ha)))
      hsp' hind' hpre' ht3_0 ht3_ne
  obtain ⟨z₇, t₇, h7_ex, hb7, hbr7, hr7, hfib7, ht7, hm7, hmod7, hpot7⟩ :=
    esCallIsEmpty_step hSpace hKfib hb6 hbr6 hfib6
  have hl7 : z₇.regs esLocked = 1 := (hr7 esLocked (by decide) (by decide)).trans hl6
  have hp7 := esPot_fib_delta (mCap := mCap) hl6 hl7 hfib6 hfib7 hm7
  have hbody_ex : ExecWithin w esRepairBody z z₇ (t_ext + t_sc + t_br + t₇) :=
    (execWithin_append hext_ex (hsc_ex.seq (hbr_ex.seq h7_ex))).mono (by omega)
  refine ⟨z₇, _, qS₆, hbody_ex, hb7, hbr7, hl7, hfib7, esGraph_of_fib hm7 hG6,
    esRepairInv_of_mem_eq (fun a ha => hm7 a (by rcases ha with h | h | h <;> omega)) hR6,
    ht7, esModifies_trans hz₃_mod (esModifies_trans hmod6 hmod7), ?_⟩
  rw [← hdom_ext, Nat.mul_add, Nat.mul_one] at hpz₂
  unfold esQueueCredit at hpz₂
  omega

/-- Compact `esRepairLoopCode` proof via `ExecWithin.loop_potential_retain` and the shared
`FibonacciHeap` step helpers. -/
private theorem esRepairLoopCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {qState : IndexedMinPQ.State n} {x : Data rES}
    (hsrc_s : s.source = source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (hfib : FibonacciHeap.FibInv n capD w base qState (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : ESRepairInv n mCap capD base s inLists qState x) :
    ∃ y t, ExecWithin w esRepairLoopCode x y t ∧
    y.Bounded w ∧ ESBaseRegs n mCap capD source base y ∧ y.regs esLocked = 1 ∧
    FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (y.comap fFib) ∧
    ESGraphInv n mCap WMax base s loaded inLists outLists y ∧
    ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + evenShiloachPotential n mCap capD base y ≤
    evenShiloachPotential n mCap capD base x + 22 := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  obtain ⟨x₁, t₁, hx₁_ex, hx₁_bnd, hx₁_br, hx₁_regs, hx₁_fib, hx₁_t7, hx₁_mem, hx₁_mod, hx₁_pot⟩ :=
    esCallIsEmpty_step hSpace hKfib hb hbr hfib
  have hx₁_lock : x₁.regs esLocked = 1 := (hx₁_regs esLocked (by decide) (by decide)).trans hlock
  have hpx₁ := esPot_fib_delta (mCap := mCap) hlock hx₁_lock hfib hx₁_fib hx₁_mem
  let I (z : Data rES) : Prop := ∃ qS : IndexedMinPQ.State n,
      z.Bounded w ∧ ESBaseRegs n mCap capD source base z ∧ z.regs esLocked = 1 ∧
      FibonacciHeap.FibInv n capD w base qS (z.comap fFib) ∧
      ESGraphInv n mCap WMax base s loaded inLists outLists z ∧
      ESRepairInv n mCap capD base s inLists qS z ∧ (z.regs esT7 = 0 ↔ IndexedMinPQ.dom qS ≠ ∅) ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem
  have hbody : ∀ z, I z → (Cond.eq esT7 esZeroP).Holds z →
      ∃ y' T', ExecWithin w esRepairBody z y' T' ∧ I y' ∧
        T' + 2 + evenShiloachPotential n mCap capD base y' ≤
          evenShiloachPotential n mCap capD base z := by
    intro z ⟨qS, hzb, hzbr, hzlock, hzfib, hzG, hzR, hzt7, hzmod⟩ hc
    have hdom_ne : IndexedMinPQ.dom qS ≠ ∅ :=
      hzt7.mp (by simpa [Cond.holds_eq, hzbr.regs_zeroP] using hc)
    obtain ⟨y', T', qS₆, hex, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      esRepairBody_step hSpace hVal hsrc_s hzb hzbr hzlock hzfib hzG hzR hdom_ne hzmod
    exact ⟨y', T', hex, ⟨qS₆, h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
  obtain ⟨y, T_loop, hloop_ex, ⟨qFin, hy_bnd, hy_br, hy_lock, hy_fib, hy_G, hy_R, hy_t7, hy_mod⟩,
    hexit, hpot_loop⟩ := ExecWithin.loop_potential_retain I (evenShiloachPotential n mCap capD base)
      hbody ⟨qState, hx₁_bnd, hx₁_br, hx₁_lock, hx₁_fib, esGraph_of_fib hx₁_mem hG,
        esRepairInv_of_mem_eq (fun a ha => hx₁_mem a (by rcases ha with h | h | h <;> omega)) hR,
        hx₁_t7, hx₁_mod⟩
  have hdom0 : IndexedMinPQ.dom qFin = ∅ := by
    by_contra hne
    exact hexit (by simp [Cond.holds_eq, hy_t7.mpr hne, hy_br.regs_zeroP])
  have hqfin : qFin = IndexedMinPQ.empty n := funext fun v =>
    IndexedMinPQ.notMem_dom_iff.mp (by rw [hdom0]; simp)
  subst hqfin
  exact ⟨y, t₁ + T_loop, execWithin_append hx₁_ex hloop_ex, hy_bnd, hy_br, hy_lock, hy_fib,
    hy_G, hy_R, hy_mod, by omega⟩
private theorem ESRepairInv.weakenEdge_tri {n mCap capD base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {inLists : Fin n → List (Fin mCap)} {x : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n}
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    (∀ e arc, s'.edges e = some arc →
      esDistOf n base x arc.dst ≤ esDistOf n base x arc.src + arc.weight) ∧
    (∀ v e, (∀ arc, s.edges e = some arc →
        esDistOf n base x v < esDistOf n base x arc.src + arc.weight) →
      ∀ arc', s'.edges e = some arc' →
        esDistOf n base x v < esDistOf n base x arc'.src + arc'.weight) := by
  refine ⟨fun e arc hopt => ?_, fun v e hpre arc' hopt' => ?_⟩
  · by_cases he : e = eid
    · subst he
      obtain ⟨hs, hd, hlt⟩ := he_weak arc hopt
      have := hR_old.tri e arc₀ he_old
      rw [hs, hd]
      omega
    · rw [he_other e he] at hopt
      exact hR_old.tri e arc hopt
  · by_cases he : e = eid
    · subst he
      obtain ⟨hs, _, hlt⟩ := he_weak arc' hopt'
      have := hpre arc₀ he_old
      rw [hs]
      omega
    · rw [he_other e he] at hopt'
      exact hpre arc' hopt'

private theorem ESRepairInv.weakenEdge_advance {n mCap capD WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {qS : IndexedMinPQ.State n}
    {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_eq : s'.source = s.source)
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀)
    (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hzm : ∀ a, base + (9 * n + 1) ≤ a → a ≠ base + (11 * n + 1) + arc₀.dst.val →
      z.mem a = x.mem a)
    (hzc : esInCurOf n base z arc₀.dst = esInNextOf n mCap base x eid)
    (hqs : ∀ v k, qS v = some k → v ≠ s'.source ∧ k = esDistOf n base x v ∧ k ≤ capD)
    (hv0q : arc₀.dst ≠ s'.source → esDistOf n base x arc₀.dst ≤ capD → qS arc₀.dst ≠ none) :
    ESRepairInv n mCap capD base s' inLists qS z := by
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  obtain ⟨htri_s', hpre_s'⟩ := hR_old.weakenEdge_tri he_old he_other he_weak
  have hd : esDistOf n base z = esDistOf n base x :=
    memSlice_eq fun a h1 h2 => hzm a h1 (by omega)
  have hin : esInNextOf n mCap base z = esInNextOf n mCap base x :=
    memSlice_eq fun a h1 _ => hzm a (by omega) (by omega)
  refine ⟨by rw [hd, hsrc_eq]; exact hR_old.dist_source, fun v => hd ▸ hR_old.dist_le v,
    fun e arc h => hd ▸ htri_s' e arc h, fun v k h => hd ▸ hqs v k h, fun v => ?_⟩
  by_cases hv : v = v₀
  · subst hv
    refine ⟨pre₀ ++ [eid], rest₀, by simp [v₀, hsp₀, hsuf₀_eq],
      by rw [hin, hzc]; exact hind_rest₀, fun e he arc' hopt' => ?_,
      fun hvs hq hle => by rw [hd] at hle; exact absurd hq (hv0q hvs hle)⟩
    rw [hd]
    rcases List.mem_append.mp he with h1 | h2
    · exact hpre_s' v₀ e (hpre₀ e h1) arc' hopt'
    · simp only [List.mem_singleton] at h2
      subst e
      obtain ⟨hs, _, hlt⟩ := he_weak arc' hopt'
      have htri0 : esDistOf n base x v₀ ≤ esDistOf n base x arc₀.src + arc₀.weight :=
        hR_old.tri eid arc₀ he_old
      rw [hs]
      omega
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR_old.cur_split v
    have hne : v.val ≠ v₀.val := Fin.val_ne_of_ne hv
    refine ⟨pre, suf, hsp,
      by rw [hin, show esInCurOf n base z v = esInCurOf n base x v from hzm _ (by omega) (by omega)]
         exact hind,
      fun e he arc' hopt' => hd ▸ hpre_s' v e (hpre e he) arc' hopt', fun hvs _ hle => ?_⟩
    rw [hd] at hle ⊢
    obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar (hsrc_eq ▸ hvs) rfl hle
    have he_ne : e ≠ eid := fun h => by
      subst h
      have : e ∈ inLists v := by rw [hsp, hsuf]; simp
      exact hv (Fin.ext (((hG.in_mem v e).mp this).right.symm.trans he_dst))
    exact ⟨e, rest, arc, hsuf, (he_other e he_ne).symm ▸ hopt, htight⟩

private theorem ESRepairInv.weakenEdge_keep {n mCap capD WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n}
    (hsrc_eq : s'.source = s.source)
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hcur : esInCurOf n base x arc₀.dst ≠ eid.val + 1) :
    ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) x := by
  obtain ⟨htri_s', hpre_s'⟩ := hR_old.weakenEdge_tri he_old he_other he_weak
  refine ⟨by rw [hsrc_eq]; exact hR_old.dist_source, hR_old.dist_le, htri_s',
    fun _ _ h => by simp [IndexedMinPQ.empty] at h, fun v => ?_⟩
  obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hR_old.cur_split v
  refine ⟨pre, suf, hsp, hind, fun e he arc' hopt' => hpre_s' v e (hpre e he) arc' hopt',
    fun hvs _ hle => ?_⟩
  obtain ⟨e, rest, arc, hsuf, hopt, htight⟩ := hpar (hsrc_eq ▸ hvs) rfl hle
  have he_ne : e ≠ eid := fun h => by
    subst h
    have : e ∈ inLists v := by rw [hsp, hsuf]; simp
    have hv0 : v = arc₀.dst := Fin.ext (((hG.in_mem v e).mp this).right.symm.trans he_dst)
    subst hv0
    rw [hsuf] at hind
    exact hcur (by generalize hcv : esInCurOf n base x arc₀.dst = cv at hind; cases hind; rfl)
  exact ⟨e, rest, arc, hsuf, (he_other e he_ne).symm ▸ hopt, htight⟩

private theorem esMaybeRepair_enqueue_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z₁ : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hvsrc : arc₀.dst ≠ s'.source)
    (hdv_cap : esDistOf n base x arc₀.dst < capD + 1)
    (hbr : ESBaseRegs n mCap capD source base x) (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀) (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind₀ : IndList (esInNextOf n mCap base x) (esInCurOf n base x arc₀.dst) suf₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hb1 : z₁.Bounded w) (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → z₁.regs i = x.regs i)
    (hl1_eq : z₁.regs esLocked = x.regs esLocked)
    (hfr_eq : ∀ j : Fin FibonacciHeap.rFib, z₁.regs (fFib j) = x.regs (fFib j))
    (hm_eq : ∀ a, a ≠ base + (11 * n + 1) + arc₀.dst.val → z₁.mem a = x.mem a)
    (hcur1 : esInCurOf n base z₁ arc₀.dst = esInNextOf n mCap base x eid)
    (ht0_1 : z₁.regs esT0 = arc₀.dst.val) (ht2_1 : z₁.regs esT2 = esDistOf n base x arc₀.dst) :
    ∃ z₂ t_i y t_r,
      ExecWithin w (FibonacciHeap.code.callInsert fFib esZeroP esOneP esT0 esT2) z₁ z₂ t_i ∧
      ExecWithin w esRepairLoopCode z₂ y t_r ∧
      ESInv n mCap capD WMax w base source s' y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t_r + t_i + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 160 + evenShiloachPotential n mCap capD base x := by
  have hKfib : Fits w capD := hVal.of_le (by omega)
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  have hdv_cap' : esDistOf n base x v₀ < capD + 1 := hdv_cap
  obtain ⟨hbr1, hl1, hfib1, hdrop⟩ := esAdvInCur_step v₀ hb1 hbr hlock hfib hbr_eq hl1_eq hfr_eq
    hm_eq (hsuf₀_eq ▸ hind₀) hind_rest₀ hcur1
  obtain ⟨z₂, t_i, hi_ex, hb2, hbr2, hr2, hfib2, hdom2, hm2, hmod2, hpot2⟩ :=
    esCallInsert_step hSpace hKfib esT0 esT2 (by decide) (by decide) v₀
      (esDistOf n base x v₀) hb1 hbr1 ht0_1 ht2_1 hfib1 rfl (by omega)
  have hl2 : z₂.regs esLocked = 1 := (hr2 esLocked (by decide)).trans hl1
  have hpd2 := esPot_fib_delta (mCap := mCap) hl1 hl2 hfib1 hfib2 hm2
  have hG2 : ESGraphInv n mCap WMax base s' loaded inLists outLists z₂ :=
    esGraph_of_non_dist_cur (fun a h1 h2 => (hm2 a (by omega)).trans
      (hm_eq a (by rcases h2 with h2 | h2 <;> omega))) hG
  have hR2 := hR_old.weakenEdge_advance
    (qS := Function.update (IndexedMinPQ.empty n) v₀ (some (esDistOf n base x v₀)))
    hsrc_eq hG he_old he_dst he_other he_weak hsp₀ hsuf₀_eq
    hind_rest₀ hpre₀ (fun a h1 h2 => (hm2 a h1).trans (hm_eq a h2))
    ((hm2 _ (by omega)).trans hcur1)
    (fun v k hqv => by
      by_cases hv : v = v₀
      · subst hv
        simp only [Function.update_self, Option.some.injEq] at hqv
        exact ⟨hvsrc, hqv.symm, by omega⟩
      · simp [Function.update_of_ne hv, IndexedMinPQ.empty] at hqv)
    (fun _ _ => by simp [v₀])
  obtain ⟨y, t_r, hr_ex, hy_bnd, hy_br, hy_lock, hy_fib, hy_G, hy_R, hy_mod, hy_pot⟩ :=
    esRepairLoopCode_exec hSpace hVal hsrc_s' hb2 hbr2 hl2 hfib2 hG2 hR2
  refine ⟨z₂, t_i, y, t_r, hi_ex, hr_ex,
    ⟨hy_bnd, hsrc_s', hD_s', hy_br, hy_fib, by simp [hy_lock, hlock_s'],
      loaded, inLists, outLists, hy_G, fun h => by simp [hlock_s'] at h, fun _ => hy_R⟩,
    fun a ha => (hy_mod a ha).trans ((hmod2 a ha).trans (hm_eq a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega))),
    ?_⟩
  rw [hdom2, IndexedMinPQ.dom_empty, Finset.card_empty] at hpd2
  omega

private theorem esMaybeRepair_advDone {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x y : Data rES}
    {eid : Fin mCap} {arc₀ : WeightedArc n} {pre₀ suf₀ rest₀ : List (Fin mCap)}
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hlock : x.regs esLocked = 1)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight)
    (hsp₀ : inLists arc₀.dst = pre₀ ++ suf₀) (hsuf₀_eq : suf₀ = eid :: rest₀)
    (hind₀ : IndList (esInNextOf n mCap base x) (esInCurOf n base x arc₀.dst) suf₀)
    (hind_rest₀ : IndList (esInNextOf n mCap base x) (esInNextOf n mCap base x eid) rest₀)
    (hpre₀ : ∀ e ∈ pre₀, ∀ arc, s.edges e = some arc →
      esDistOf n base x arc₀.dst < esDistOf n base x arc.src + arc.weight)
    (hby : y.Bounded w) (hbry : ESBaseRegs n mCap capD source base y) (hlky : y.regs esLocked = 1)
    (hfry : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = x.regs (fFib j))
    (hmy : ∀ a, a ≠ base + (11 * n + 1) + arc₀.dst.val → y.mem a = x.mem a)
    (hcur_y : esInCurOf n base y arc₀.dst = esInNextOf n mCap base x eid)
    (hnoq : arc₀.dst ≠ s'.source → esDistOf n base x arc₀.dst ≤ capD → False) :
    ESInv n mCap capD WMax w base source s' y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    evenShiloachPotential n mCap capD base y + esInCredit ≤
      evenShiloachPotential n mCap capD base x := by
  have hv₀_lt := arc₀.dst.isLt
  have hdrop := esPot_adv_inCur (capD := capD) hby arc₀.dst hlock hlky hfry hmy
    (hsuf₀_eq ▸ hind₀) hind_rest₀ hcur_y
  exact ⟨⟨hby, hsrc_s', hD_s', hbry,
    fibInv_of_es_mem_regs (x := x) hby (fun j _ => hfry j)
      (fun a ha => hmy a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)) hfib,
    by simp [hlky, hlock_s'], loaded, inLists, outLists,
    esGraph_of_non_dist_cur (fun a _ h2 => hmy a (by rcases h2 with h2 | h2 <;> omega)) hG,
    fun h => by simp [hlock_s'] at h,
    fun _ => hR_old.weakenEdge_advance hsrc_eq hG he_old he_dst he_other he_weak hsp₀ hsuf₀_eq
      hind_rest₀ hpre₀ (fun a _ hne => hmy a hne) hcur_y
      (fun _ _ h => by simp [IndexedMinPQ.empty] at h) (fun h1 h2 => (hnoq h1 h2).elim)⟩,
    fun a ha => hmy a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega), hdrop.le⟩

private theorem esMaybeRepairCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)} {inLists outLists : Fin n →
    List (Fin mCap)} {x : Data rES} (eid : Fin mCap) (arc₀ : WeightedArc n)
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD) (hlock_s' : s'.locked = true)
    (hsrc_eq : s'.source = s.source) (hb : x.Bounded w) (hbr : ESBaseRegs n mCap capD source base x)
    (hlock : x.regs esLocked = 1) (harg0 : x.regs esArg0 = eid.val)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists x)
    (hR_old : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (he_dst : esDstOf n mCap base x eid = arc₀.dst.val)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
    arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    ∃ y t, ExecWithin w esMaybeRepairCode x y t ∧ ESInv n mCap capD WMax w base source s' y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + evenShiloachPotential n mCap capD base y ≤
    esQueueCredit n + 200 + evenShiloachPotential n mCap capD base x := by
  let v₀ := arc₀.dst
  have hv₀_lt := v₀.isLt
  have he_lt := eid.isLt
  have hdst_mem : x.mem (base + (13 * n + 1) + mCap + eid.val) = v₀.val := he_dst
  refine WP.bounded hb ?_
  by_cases hcur : esInCurOf n base x v₀ = eid.val + 1
  · obtain ⟨pre₀, suf₀, hsp₀, hind₀, hpre₀, _⟩ := hR_old.cur_split v₀
    obtain ⟨rest₀, hsuf₀_eq, hind_rest₀⟩ := hind₀.cons_of_head_eq_succ hcur
    have hcur_mem : x.mem (base + (11 * n + 1) + v₀.val) = eid.val + 1 := hcur
    have hsrc_v : source.val = s'.source.val := by rw [hsrc_s']
    by_cases hvsrc : v₀ = s'.source
    · have hvsrc_v : v₀.val = source.val := by rw [hvsrc, hsrc_s']
      have hcur_src : x.mem (base + (11 * n + 1) + source.val) = eid.val + 1 := hvsrc_v ▸ hcur_mem
      wram_exec [esMaybeRepairCode, hbr.regs_dstBase, hbr.regs_inCurBase, hbr.regs_oneP,
        hbr.regs_inNextBase, hbr.regs_src, hbr.regs_zeroP, harg0, hdst_mem, hcur_mem, hcur_src,
        hvsrc_v]
      · intro hby
        obtain ⟨hI, hM, hP⟩ := esMaybeRepair_advDone hsrc_s' hD_s' hlock_s' hsrc_eq hlock hfib hG
          hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀ hind_rest₀ hpre₀ hby
          (esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp)) (by wram_simp [hlock])
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by wram_simp [hvsrc_v])
          (by
            simp only [esInCurOf, esInNextOf]
            wram_simp)
          (fun h _ => h hvsrc)
        exact ⟨hI, hM, by omega⟩
    · have hvsrc_v : v₀.val ≠ source.val := fun h => hvsrc (Fin.ext (h.trans hsrc_v))
      by_cases hdv_cap : esDistOf n base x v₀ < capD + 1
      · wram_exec [esMaybeRepairCode, hbr.regs_dstBase, hbr.regs_inCurBase, hbr.regs_oneP,
          hbr.regs_inNextBase, hbr.regs_src, hbr.regs_distBase, hbr.regs_capD, harg0, hdst_mem,
          hcur_mem, hvsrc_v, show x.mem (base + (9 * n + 1) + v₀.val) < capD + 1 from hdv_cap]
        · refine WP.name fun z₁ hz₁ => ?_
          have hb1 : z₁.Bounded w := by
            subst hz₁
            wram_bounded
            all_goals first | exact hSpace.of_le (by unfold evenShiloachSpace; omega)
                            | exact hVal.of_le (by omega)
          subst hz₁
          obtain ⟨z₂, t_i, y, t_r, hi_ex, hr_ex, hI, hM, hP⟩ :=
            esMaybeRepair_enqueue_step hSpace hVal hsrc_s' hD_s' hlock_s' hsrc_eq hvsrc hdv_cap
              hbr hlock hfib hG hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀
              hind_rest₀ hpre₀ hb1 (fun i _ _ => by wram_simp) (by wram_simp)
              (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
              (fun a ha => by wram_simp) (by simp only [esInCurOf, esInNextOf]; wram_simp)
              (by wram_simp [v₀]) (by wram_simp [v₀, esDistOf])
          exact WP.of_execWithin hi_ex (WP.of_execWithin hr_ex fun _ => ⟨hI, hM, by omega⟩)
      · wram_exec [esMaybeRepairCode, hbr.regs_dstBase, hbr.regs_inCurBase, hbr.regs_oneP,
          hbr.regs_inNextBase, hbr.regs_src, hbr.regs_distBase, hbr.regs_capD, hbr.regs_zeroP,
          harg0, hdst_mem, hcur_mem, hvsrc_v,
          show ¬x.mem (base + (9 * n + 1) + v₀.val) < capD + 1 from hdv_cap]
        · intro hby
          obtain ⟨hI, hM, hP⟩ := esMaybeRepair_advDone hsrc_s' hD_s' hlock_s' hsrc_eq hlock hfib hG
            hR_old he_old he_dst he_other he_weak hsp₀ hsuf₀_eq hind₀ hind_rest₀ hpre₀ hby
            (esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp)) (by wram_simp [hlock])
            (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
            (fun a ha => by wram_simp) (by simp only [esInCurOf, esInNextOf]; wram_simp)
            (fun _ hle => by dsimp only [v₀] at hdv_cap; omega)
          exact ⟨hI, hM, by omega⟩
  · wram_exec [esMaybeRepairCode, hbr.regs_dstBase, hbr.regs_inCurBase, hbr.regs_oneP,
      hbr.regs_zeroP, harg0, hdst_mem,
      show x.mem (base + (11 * n + 1) + v₀.val) ≠ eid.val + 1 from hcur]
    · intro hby
      have hpe : evenShiloachPotential n mCap capD base
          ((((((x.set esT1 (base + (13 * n + 1) + mCap + eid.val)).set esT0 v₀.val).set
            esT1 (base + (11 * n + 1) + v₀.val)).set
            esT2 (x.mem (base + (11 * n + 1) + v₀.val))).set
            esT3 (eid.val + 1)).set esT1 0) =
          evenShiloachPotential n mCap capD base x :=
        evenShiloachPotential_supported
          (fun i hi => by simp (disch := first | decide | exact hi) only [esSet_regs_of_gt])
          (fun _ _ => rfl)
      exact ⟨⟨hby, hsrc_s', hD_s', esBaseRegs_of_eq hbr (fun i _ _ => by wram_simp),
        fibInv_of_es_mem_regs (x := x) hby
          (fun j _ => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl) hfib,
        by wram_simp [hlock, hlock_s'], loaded, inLists, outLists,
        esGraph_of_fib (x := x) (fun _ _ => rfl) hG, fun h => by simp [hlock_s'] at h,
        fun _ => esRepairInv_of_mem_eq (x := x) (fun _ _ => rfl)
          (hR_old.weakenEdge_keep hsrc_eq hG he_old he_dst he_other he_weak hcur)⟩,
        Modifies.refl _ _, by
          rw [hpe]
          unfold esQueueCredit
          omega⟩
private theorem esRepairInv_of_act_wt {n mCap capD base : ℕ} {s : DecrementalSSSPState n mCap}
    {inLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
    x₁.mem a = x.mem a) (hR0 : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x) :
    ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x₁ :=
  esRepairInv_of_mem_eq (fun a ha => hm a (by rcases ha with h | h | h <;> omega)) hR0
private theorem esPot_of_act_wt {n mCap capD base : ℕ} {x x₁ : Data rES}
    (hl : x₁.regs esLocked = x.regs esLocked)
    (hfr : ∀ j : Fin FibonacciHeap.rFib, x₁.regs (fFib j) = x.regs (fFib j))
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
    x₁.mem a = x.mem a) :
    evenShiloachPotential n mCap capD base x₁ = evenShiloachPotential n mCap capD base x :=
  esPot_of_mem_eq hl (fun j _ => hfr j) fun a ha => hm a (by rcases ha with h | h <;> omega)
private theorem esGraph_of_act_wt {n mCap WMax base : ℕ}
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (hm : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨ base + (13 * n + 1) + 4 * mCap ≤ a →
      x₁.mem a = x.mem a)
    (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hB : ∀ e ∈ loaded, esSrcOf n mCap base x₁ e < n ∧ esDstOf n mCap base x₁ e < n ∧
      0 < esWtOf n mCap base x₁ e ∧ esWtOf n mCap base x₁ e ≤ WMax)
    (hE : ∀ e : Fin mCap, match s'.edges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base x₁ e = 1 ∧
        esSrcOf n mCap base x₁ e = arc.src.val ∧ esDstOf n mCap base x₁ e = arc.dst.val ∧
        esWtOf n mCap base x₁ e = arc.weight
      | none => esActOf n mCap base x₁ e = 0) :
    ESGraphInv n mCap WMax base s' loaded inLists outLists x₁ :=
  esGraph_of_views
    (funext fun v => hm _ (Or.inl (by have := v.isLt; omega)))
    (funext fun v => hm _ (Or.inl (by have := v.isLt; omega)))
    (funext fun e => hm _ (Or.inl (by have := e.isLt; omega)))
    (funext fun e => hm _ (Or.inl (by have := e.isLt; omega)))
    (funext fun e => hm _ (Or.inr (by omega)))
    (funext fun e => hm _ (Or.inr (by omega))) hG hB hE
private theorem esActWtUpdate_maybeRepair {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (eid : Fin mCap) (arc₀ : WeightedArc n) (addr : ℕ)
    (haddr : base + (13 * n + 1) + 2 * mCap ≤ addr ∧ addr < base + (13 * n + 1) + 4 * mCap)
    (hsrc_s : s.source = source) (hD_s : s.capD = capD) (hlock_s : s.locked = true)
    (hsrc_eq : s'.source = s.source) (hD_eq : s'.capD = s.capD) (hlock_eq : s'.locked = s.locked)
    (hbr : ESBaseRegs n mCap capD source base x)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x.comap fFib))
    (hlock_x : x.regs esLocked = 1) (hG : ESGraphInv n mCap WMax base s loaded inLists outLists x)
    (hR : ESRepairInv n mCap capD base s inLists (IndexedMinPQ.empty n) x)
    (he_old : s.edges eid = some arc₀) (hbx₁ : x₁.Bounded w)
    (hbr_eq : ∀ i : Fin rES, 42 ≤ i.val → i.val ≤ 59 → x₁.regs i = x.regs i)
    (hfib_r : ∀ j : Fin FibonacciHeap.rFib, x₁.regs (fFib j) = x.regs (fFib j))
    (hlock1 : x₁.regs esLocked = x.regs esLocked) (harg0 : x₁.regs esArg0 = eid.val)
    (hm_o : ∀ a, a ≠ addr → x₁.mem a = x.mem a)
    (hB : ∀ e ∈ loaded, esSrcOf n mCap base x₁ e < n ∧ esDstOf n mCap base x₁ e < n ∧
      0 < esWtOf n mCap base x₁ e ∧ esWtOf n mCap base x₁ e ≤ WMax)
    (hE : ∀ e : Fin mCap, match s'.edges e with
      | some arc => e ∈ loaded ∧ esActOf n mCap base x₁ e = 1 ∧
        esSrcOf n mCap base x₁ e = arc.src.val ∧ esDstOf n mCap base x₁ e = arc.dst.val ∧
        esWtOf n mCap base x₁ e = arc.weight
      | none => esActOf n mCap base x₁ e = 0)
    (he_other : ∀ e, e ≠ eid → s'.edges e = s.edges e)
    (he_weak : ∀ arc', s'.edges eid = some arc' →
      arc'.src = arc₀.src ∧ arc'.dst = arc₀.dst ∧ arc₀.weight < arc'.weight) :
    WP w esMaybeRepairCode x₁ fun y t =>
      ESInv n mCap capD WMax w base source s' y ∧
      Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
      t + evenShiloachPotential n mCap capD base y ≤
        esQueueCredit n + 200 + evenShiloachPotential n mCap capD base x := by
  have hm_aw : ∀ a, a < base + (13 * n + 1) + 2 * mCap ∨
      base + (13 * n + 1) + 4 * mCap ≤ a → x₁.mem a = x.mem a :=
    fun a h => hm_o a (by rcases h with h | h <;> omega)
  have hfib₁ : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (x₁.comap fFib) :=
    fibInv_of_es_mem_regs (x := x) hbx₁ (fun j _ => hfib_r j)
      (fun a ha => hm_o a (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega)) hfib
  have hG₁ := esGraph_of_act_wt hm_aw hG hB hE
  have hpx₁ := esPot_of_act_wt (capD := capD) hlock1 hfib_r hm_aw
  have hm_e := hG.edges_match eid
  rw [he_old] at hm_e
  obtain ⟨y, t_r, hr_ex, hy_inv, hy_mod, hy_pot⟩ :=
    esMaybeRepairCode_exec hSpace hVal (s := s) (s' := s') eid arc₀
      (hsrc_eq.trans hsrc_s) (hD_eq.trans hD_s) (hlock_eq.trans hlock_s) hsrc_eq
      hbx₁ (esBaseRegs_of_eq hbr hbr_eq) (hlock1.trans hlock_x) harg0 hfib₁ hG₁
      (esRepairInv_of_act_wt hm_aw hR) he_old
      ((hm_o _ (by have := eid.isLt; omega)).trans hm_e.right.right.right.left) he_other he_weak
  exact WP.of_execWithin hr_ex ⟨hy_inv, fun a ha => by
    rw [hy_mod a ha]
    exact hm_o a (by simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega),
    by omega⟩
private theorem esDeleteEdgeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.deleteEdge eid)) (harg0 : x.regs esArg0 = eid.val) :
    ∃ y t, ExecWithin w esDeleteEdgeCode x y t ∧
    ESInv n mCap capD WMax w base source { s with edges := Function.update s.edges eid none } y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + evenShiloachPotential n mCap capD base y ≤
    esQueueCredit n + 220 + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hlock_s, hsome⟩ := hval
  cases he_old : s.edges eid with
  | none => simp [he_old] at hsome
  | some arc₀ =>
    obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, _, hR⟩ := hinv
    have hlock1 : x.regs esLocked = 1 := by simpa [hlock_s] using hlock_x
    have he_lt := eid.isLt
    refine WP.bounded hb ?_
    wram_exec [esDeleteEdgeCode, hbr.regs_actBase, hbr.regs_zeroP, harg0]
    · refine WP.name fun x₁ hx₁ => ?_
      have hbx₁ : x₁.Bounded w := by
        subst hx₁
        wram_bounded
        all_goals exact hSpace.of_le (by unfold evenShiloachSpace; omega)
      have hm_o (a : ℕ) (hne : a ≠ base + (13 * n + 1) + 3 * mCap + eid.val) :
          x₁.mem a = x.mem a := by
        subst hx₁
        wram_simp
      refine (esActWtUpdate_maybeRepair (s' := { s with edges := Function.update s.edges eid none })
          hSpace hVal eid arc₀ (base + (13 * n + 1) + 3 * mCap + eid.val) (by omega)
          hsrc_s hD_s hlock_s rfl rfl rfl hbr hfib hlock1 hG (hR hlock_s)
          he_old hbx₁ (fun i _ _ => by subst hx₁; wram_simp)
          (fun j => by subst hx₁; simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [harg0]) hm_o
          (fun e he => by
            have := e.isLt
            rw [show esSrcOf n mCap base x₁ e = esSrcOf n mCap base x e from hm_o _ (by omega),
              show esDstOf n mCap base x₁ e = esDstOf n mCap base x e from hm_o _ (by omega),
              show esWtOf n mCap base x₁ e = esWtOf n mCap base x e from hm_o _ (by omega)]
            exact hG.loaded_bounds e he)
          (fun e => by
            by_cases he : e = eid
            · subst he
              simp only [Function.update_self, esActOf]
              subst hx₁
              wram_simp
            · have := e.isLt
              have := Fin.val_ne_of_ne he
              simp only [Function.update_of_ne he]
              have hm := hG.edges_match e
              cases hopt : s.edges e <;> simp only [hopt] at hm ⊢
              · exact (hm_o _ (by omega)).trans hm
              · rw [show esActOf n mCap base x₁ e = esActOf n mCap base x e from hm_o _ (by omega),
                  show esSrcOf n mCap base x₁ e = esSrcOf n mCap base x e from hm_o _ (by omega),
                  show esDstOf n mCap base x₁ e = esDstOf n mCap base x e from hm_o _ (by omega),
                  show esWtOf n mCap base x₁ e = esWtOf n mCap base x e from hm_o _ (by omega)]
                exact hm)
          (fun e he => Function.update_of_ne he none s.edges)
          (fun _ h => by simp at h)).mono fun _ _ ⟨hI, hM, hP⟩ _ => ⟨hI, hM, by omega⟩
private theorem esIncreaseWeightCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (eid : Fin mCap) (newW : ℕ)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s (.increaseWeight eid newW))
    (harg0 : x.regs esArg0 = eid.val) (harg1 : x.regs esArg1 = newW) :
    ∃ y t, ExecWithin w esIncreaseWeightCode x y t ∧
    ESInv n mCap capD WMax w base source (decrementalStep s (.increaseWeight eid newW)).fst y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + evenShiloachPotential n mCap capD base y ≤
    esQueueCredit n + 220 + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hlock_s, hmatch⟩ := hval
  cases he_old : s.edges eid with
  | none => simp [he_old] at hmatch
  | some arc₀ =>
    simp only [he_old] at hmatch
    obtain ⟨hwt_pos, hwt_lt, hwt_le⟩ := hmatch
    obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, hlock_x, loaded, inLists, outLists, hG, _, hR⟩ := hinv
    have hlock1 : x.regs esLocked = 1 := by simpa [hlock_s] using hlock_x
    have hm_e := hG.edges_match eid
    rw [he_old] at hm_e
    have he_lt := eid.isLt
    let s' : DecrementalSSSPState n mCap :=
      { s with edges := Function.update s.edges eid (some { arc₀ with weight := newW }) }
    rw [show (decrementalStep s (.increaseWeight eid newW)).fst = s' by
      simp [decrementalStep, he_old, s']]
    refine WP.bounded hb ?_
    wram_exec [esIncreaseWeightCode, hbr.regs_wtBase, harg0, harg1]
    · refine WP.name fun x₁ hx₁ => ?_
      have hbx₁ : x₁.Bounded w := by
        subst hx₁
        wram_bounded
        all_goals first | exact hSpace.of_le (by unfold evenShiloachSpace; omega)
                        | exact hVal.of_le (by omega)
      have hm_o (a : ℕ) (hne : a ≠ base + (13 * n + 1) + 2 * mCap + eid.val) :
          x₁.mem a = x.mem a := by
        subst hx₁
        wram_simp
      refine (esActWtUpdate_maybeRepair (s' := s') hSpace hVal eid arc₀
          (base + (13 * n + 1) + 2 * mCap + eid.val) (by omega)
          hsrc_s hD_s hlock_s rfl rfl rfl hbr hfib hlock1 hG (hR hlock_s)
          he_old hbx₁ (fun i _ _ => by subst hx₁; wram_simp)
          (fun j => by subst hx₁; simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (by subst hx₁; wram_simp) (by subst hx₁; wram_simp [harg0]) hm_o
          (fun e he => by
            have := e.isLt
            rw [show esSrcOf n mCap base x₁ e = esSrcOf n mCap base x e from hm_o _ (by omega),
              show esDstOf n mCap base x₁ e = esDstOf n mCap base x e from hm_o _ (by omega)]
            by_cases hee : e = eid
            · subst hee
              have h5 : esWtOf n mCap base x₁ e = newW := by
                simp only [esWtOf]
                subst hx₁
                wram_simp
              have hb0 := hG.loaded_bounds e he
              rw [h5]
              exact ⟨hb0.left, hb0.right.left, by omega, hwt_le⟩
            · rw [show esWtOf n mCap base x₁ e = esWtOf n mCap base x e from
                hm_o _ (by have := Fin.val_ne_of_ne hee; omega)]
              exact hG.loaded_bounds e he)
          (fun e => by
            have := e.isLt
            rw [show esActOf n mCap base x₁ e = esActOf n mCap base x e from hm_o _ (by omega),
              show esSrcOf n mCap base x₁ e = esSrcOf n mCap base x e from hm_o _ (by omega),
              show esDstOf n mCap base x₁ e = esDstOf n mCap base x e from hm_o _ (by omega)]
            by_cases hee : e = eid
            · subst hee
              simp only [s', Function.update_self]
              have h5 : esWtOf n mCap base x₁ e = newW := by
                simp only [esWtOf]
                subst hx₁
                wram_simp
              rw [h5]
              exact ⟨hm_e.left, hm_e.right.left, hm_e.right.right.left,
                hm_e.right.right.right.left, rfl⟩
            · simp only [s', Function.update_of_ne hee]
              have hm := hG.edges_match e
              cases hopt : s.edges e <;> simp only [hopt] at hm ⊢
              · exact hm
              · rw [show esWtOf n mCap base x₁ e = esWtOf n mCap base x e from
                  hm_o _ (by have := Fin.val_ne_of_ne hee; omega)]
                exact hm)
          (fun e he => Function.update_of_ne he (some { arc₀ with weight := newW }) s.edges)
          (fun arc' h => by
            simp only [s', Function.update_self, Option.some.injEq] at h
            subst h
            exact ⟨rfl, rfl, hwt_lt⟩)).mono fun _ _ ⟨hI, hM, hP⟩ _ => ⟨hI, hM, by omega⟩

/-! ### Even-Shiloach `finalize` (Bounded Relaxation + Cursor Alignment),
  Dispatcher & Certificate -/
private structure ESFinFrame (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x z : Data rES) : Prop where
  bounded : z.Bounded w
  baseRegs : ESBaseRegs n mCap capD source base z
  fibRegs : ∀ j : Fin FibonacciHeap.rFib, z.regs (fFib j) = x.regs (fFib j)
  fib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (z.comap fFib)
  graph : ESGraphInv n mCap WMax base s' loaded inLists outLists z
  mod : Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem z.mem

private theorem ESFinFrame.step {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z y : Data rES}
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (hby : y.Bounded w) (hbry : ESBaseRegs n mCap capD source base y)
    (hrf : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = z.regs (fFib j))
    (hm : ∀ a, a < base + (9 * n + 1) ∨
      (base + (10 * n + 1) ≤ a ∧ a < base + (11 * n + 1)) ∨
      base + (12 * n + 1) ≤ a → y.mem a = z.mem a) :
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x y :=
  ⟨hby, hbry, fun j => (hrf j).trans (hFz.fibRegs j),
    fibInv_of_es_mem_regs (x := z) hby (fun j _ => hrf j)
      (fun a ha => hm a (Or.inl (by
        simp only [Block.mem_footprint, Block.Owns, FibonacciHeap.space] at ha; omega))) hFz.fib,
    esGraph_of_non_dist_cur (fun a _ h2 => hm a (by rcases h2 with h2 | h2 <;> omega)) hFz.graph,
    esModifies_trans hFz.mod fun a ha => hm a (by
      simp only [Block.mem_footprint, Block.Owns, evenShiloachSpace] at ha; omega)⟩

private theorem ESFinFrame.set {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (r : Fin rES) (v : ℕ) (hr : 61 ≤ r.val) (hv : Fits w v) :
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x (z.set r v) :=
  hFz.step ⟨fun i => by by_cases h : i = r <;> simp [h, hv, hFz.bounded.left], hFz.bounded.right⟩
    (esBaseRegs_of_eq hFz.baseRegs fun i _ h2 => Data.set_regs_of_ne
      (fun h => by rw [h] at h2; omega) _)
    (fun j => set_regs_fFib (by omega) j) (fun _ _ => rfl)

private theorem esCountLoop_exec {w N stepT : ℕ} {rIdx rLim : Fin rES} {body : Code .exact rES}
    {I : ℕ → Data rES → Prop}
    (hidx : ∀ k z, I k z → k ≤ N ∧ z.regs rIdx = k ∧ z.regs rLim = N)
    (hstep : ∀ k z, I k z → k < N → ∃ z₁, ExecWithin w body z z₁ stepT ∧ I (k + 1) z₁) :
    ∀ k z, I k z →
      ∃ z', ExecWithin w (Code.loop (.lt rIdx rLim) body) z z' ((N - k) * (stepT + 2) + 2) ∧
        I N z' := by
  intro k
  induction hr : N - k generalizing k with
  | zero =>
    intro z hI
    obtain ⟨hle, hk, hN⟩ := hidx k z hI
    have hkn : k = N := by omega
    subst hkn
    exact ⟨z, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hk, hN])).mono (by omega), hI⟩
  | succ d ih =>
    intro z hI
    obtain ⟨hle, hk, hN⟩ := hidx k z hI
    have hlt : k < N := by omega
    obtain ⟨z₁, he₁, hI₁⟩ := hstep k z hI hlt
    obtain ⟨z₂, he₂, hI₂⟩ := ih (k + 1) (by omega) z₁ hI₁
    exact ⟨z₂, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hk, hN, hlt]) he₁ he₂).mono (by
      rw [Nat.add_mul, Nat.one_mul]; omega), hI₂⟩

private theorem esFinInitLoop_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x : Data rES}
    (hFx : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x) :
    ∃ x₁, ExecWithin w esFinInitLoop x x₁ (9 * n + 4) ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₁ ∧
      (∀ v : Fin n, esDistOf n base x₁ v = capD + 1) ∧
      (∀ v : Fin n, esInCurOf n base x₁ v = esInHeadOf n base x₁ v) := by
  let I1 (k : ℕ) (z : Data rES) : Prop :=
    k ≤ n ∧ ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z ∧
    z.regs esT0 = k ∧ z.regs esT2 = capD + 1 ∧
    (∀ v : Fin n, v.val < k → esDistOf n base z v = capD + 1 ∧
      esInCurOf n base z v = esInHeadOf n base z v)
  have hloop1 := esCountLoop_exec (w := w) (rIdx := esT0) (rLim := esN)
    (body := esFinInitBody) (N := n) (stepT := 7) (I := I1)
    (fun k z hI => ⟨hI.left, hI.right.right.left, hI.right.left.baseRegs.regs_n⟩)
    (fun k z ⟨_, hFz, hkt0, hkt2, hdone⟩ hkn => by
      refine WP.exists_execWithin (WP.bounded hFz.bounded ?_)
      wram_exec [esFinInitBody, hFz.baseRegs.regs_distBase, hFz.baseRegs.regs_inHeadBase,
        hFz.baseRegs.regs_inCurBase, hFz.baseRegs.regs_oneP, hkt0, hkt2]
      · intro hby
        refine ⟨le_rfl, hkn, hFz.step hby
          (esBaseRegs_of_eq hFz.baseRegs (fun i _ _ => by wram_simp))
          (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
          (fun a ha => by rcases ha with h | ⟨h1, h2⟩ | h <;> wram_simp),
          by wram_simp, by wram_simp [hkt2], fun v hv => ?_⟩
        by_cases hvk : v.val = k
        · exact ⟨by simp only [esDistOf, hvk]; wram_simp,
                 by simp only [esInCurOf, esInHeadOf, hvk]; wram_simp⟩
        · obtain ⟨hd, hc⟩ := hdone v (by omega)
          exact ⟨by simp only [esDistOf]
                    wram_simp [show z.mem (base + (9 * n + 1) + v.val) = capD + 1 from hd],
                 by simp only [esInCurOf, esInHeadOf]
                    wram_simp [show z.mem (base + (11 * n + 1) + v.val) =
                      z.mem (base + (10 * n + 1) + v.val) from hc]⟩)
  have hwp1 : WP w esFinInitLoop x fun x₁ t => t ≤ 9 * n + 4 ∧ I1 n x₁ := by
    refine WP.bounded hFx.bounded ?_
    wram_exec [esFinInitLoop, hFx.baseRegs.regs_capD, hFx.baseRegs.regs_oneP,
      hFx.baseRegs.regs_zeroP]
    · refine WP.name fun x₀ hx₀ => ?_
      have hI0 : I1 0 x₀ := by
        subst hx₀
        exact ⟨Nat.zero_le n, (hFx.set esT2 (capD + 1) (by decide) (hVal.of_le (by omega))).set
          esT0 0 (by decide) (hVal.of_le (by omega)),
          by wram_simp, by wram_simp, fun _ hv => by omega⟩
      obtain ⟨x₁, hl_ex, hI₁⟩ := hloop1 0 x₀ hI0
      exact WP.of_execWithin hl_ex fun _ => ⟨by omega, hI₁⟩
  obtain ⟨x₁, t, he, ht, _, hF1, _, _, hdone1⟩ := hwp1
  exact ⟨x₁, he.mono ht, hF1, fun v => (hdone1 v v.isLt).left, fun v => (hdone1 v v.isLt).right⟩

private structure ESFinRelaxInnerInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x z : Data rES)
    (k e_idx : ℕ) (z' : Data rES) : Prop where
  le_mCap : e_idx ≤ mCap
  frame : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z'
  t0_eq : z'.regs esT0 = k
  t2_eq : z'.regs esT2 = e_idx
  cur_eq : ∀ v : Fin n, esInCurOf n base z' v = esInHeadOf n base z' v
  mono : ∀ v : Fin n, esDistOf n base z' v ≤ esDistOf n base z v
  ge_exact : ∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z' v
  relaxed : ∀ (e : Fin mCap) (arc : WeightedArc n), e.val < e_idx → s'.edges e = some arc →
    esDistOf n base z' arc.dst ≤ esDistOf n base z arc.src + arc.weight

private theorem esFinRelaxBody_write_inv {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' z₁ : Data rES}
    {k ei : ℕ} (hlt : ei < mCap) {arc : WeightedArc n}
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k ei z')
    (hopt : s'.edges ⟨ei, hlt⟩ = some arc)
    (hby : z₁.Bounded w) (hbr₁ : ESBaseRegs n mCap capD source base z₁)
    (hfib₁ : ∀ j, z₁.regs (fFib j) = z'.regs (fFib j))
    (hm_ne : ∀ a, a ≠ base + (9 * n + 1) + arc.dst.val → z₁.mem a = z'.mem a)
    (hm_eq : z₁.mem (base + (9 * n + 1) + arc.dst.val) = esDistOf n base z' arc.src + arc.weight)
    (ht0 : z₁.regs esT0 = k) (ht2 : z₁.regs esT2 = ei + 1)
    (hlt_c : esDistOf n base z' arc.src + arc.weight < esDistOf n base z' arc.dst)
    (hex_dst : exactTruncatedDist s' arc.dst ≤ esDistOf n base z' arc.src + arc.weight) :
    ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
      k (ei + 1) z₁ := by
  have hdist_upd (v : Fin n) :
      esDistOf n base z₁ v =
        if v = arc.dst then esDistOf n base z' arc.src + arc.weight else esDistOf n base z' v := by
    by_cases hv : v = arc.dst
    · subst hv
      simpa [esDistOf] using hm_eq
    · have := Fin.val_ne_of_ne hv
      simpa [esDistOf, hv] using hm_ne _ (by omega)
  refine ⟨hlt, hI.frame.step hby hbr₁ hfib₁
    (fun a ha => hm_ne a (by have := arc.dst.isLt; rcases ha with h | ⟨h1, h2⟩ | h <;> omega)),
    ht0, ht2,
    fun v => by
      have hv_lt := v.isLt
      have hd_lt := arc.dst.isLt
      rw [esInCurOf, esInHeadOf, hm_ne _ (by omega), hm_ne _ (by omega)]
      exact hI.cur_eq v,
    fun v => by
      rw [hdist_upd v]
      split_ifs with hv
      · subst hv
        have := hI.mono arc.dst
        omega
      · exact hI.mono v,
    fun v => by
      rw [hdist_upd v]
      split_ifs with hv
      · subst hv
        exact hex_dst
      · exact hI.ge_exact v,
    fun e arc' he hopt' => ?_⟩
  rw [hdist_upd arc'.dst]
  by_cases hee : e = ⟨ei, hlt⟩
  · subst hee
    rw [hopt, Option.some.injEq] at hopt'
    subst hopt'
    have := hI.mono arc.src
    simp only [↓reduceIte]
    omega
  · have hne : e.val ≠ ei := fun h => hee (Fin.ext h)
    have ho := hI.relaxed e arc' (by omega) hopt'
    split_ifs with hv
    · rw [hv] at ho
      omega
    · exact ho

private theorem esFinRelaxBody_some_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' : Data rES}
    {k ei : ℕ} (hlt : ei < mCap) {arc : WeightedArc n}
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k ei z')
    (hopt : s'.edges ⟨ei, hlt⟩ = some arc) :
    ∃ z₁, ExecWithin w esFinRelaxBody z' z₁ 20 ∧
      ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
        k (ei + 1) z₁ := by
  let e₀ : Fin mCap := ⟨ei, hlt⟩
  have hm0 := hI.frame.graph.edges_match e₀
  rw [hopt] at hm0
  obtain ⟨hld, hact1, hsrc_e, hdst_e, hwt_e⟩ := hm0
  have hwt_le : arc.weight ≤ WMax := by
    have h1 := (hI.frame.graph.loaded_bounds e₀ hld).right.right.right
    omega
  have hdu_le : z'.mem (base + (9 * n + 1) + arc.src.val) ≤ capD + 1 :=
    (hI.mono arc.src).trans (hdl arc.src)
  have hsu_lt := arc.src.isLt
  have hdv_lt := arc.dst.isLt
  refine WP.exists_execWithin (WP.bounded hI.frame.bounded ?_)
  wram_exec [esFinRelaxBody, hI.frame.baseRegs.regs_actBase, hI.frame.baseRegs.regs_zeroP,
    hI.frame.baseRegs.regs_oneP, hI.frame.baseRegs.regs_srcBase, hI.frame.baseRegs.regs_distBase,
    hI.frame.baseRegs.regs_wtBase, hI.frame.baseRegs.regs_dstBase, hI.t2_eq,
    show z'.mem (base + (13 * n + 1) + 3 * mCap + ei) = 1 from hact1,
    show z'.mem (base + (13 * n + 1) + ei) = arc.src.val from hsrc_e,
    show z'.mem (base + (13 * n + 1) + mCap + ei) = arc.dst.val from hdst_e,
    show z'.mem (base + (13 * n + 1) + 2 * mCap + ei) = arc.weight from hwt_e]
  · intro hby
    have hlt_c : esDistOf n base z' arc.src + arc.weight < esDistOf n base z' arc.dst := hc
    have hnd_cap : esDistOf n base z' arc.src + arc.weight ≤ capD := by
      have := (hI.mono arc.dst).trans (hdl arc.dst)
      omega
    have hex_dst : exactTruncatedDist s' arc.dst ≤ esDistOf n base z' arc.src + arc.weight := by
      have h1 := hI.ge_exact arc.src
      have hru := weightedReach_exactTruncatedDist (s := s') (v := arc.src) (by rw [hD_s]; omega)
      have := exactTruncatedDist_le_of_weightedReach
        (WeightedReach.step e₀ arc hru hopt rfl rfl (hpos_s' e₀ arc hopt) (by rw [hD_s]; omega))
      omega
    exact ⟨by omega, esFinRelaxBody_write_inv hlt hI hopt hby
      (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
      (fun j => by simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
      (fun a ha => by simp only [Data.set_mem, Data.write_mem, Function.update_of_ne ha])
      (by simp only [esDistOf, Data.set_mem, Data.write_mem, Function.update_self])
      (by wram_simp [hI.t0_eq]) (by wram_simp) hlt_c hex_dst⟩
  · intro hby
    have hge_c : esDistOf n base z' arc.dst ≤ esDistOf n base z' arc.src + arc.weight := by
      change z'.mem (base + (9 * n + 1) + arc.dst.val) ≤
        z'.mem (base + (9 * n + 1) + arc.src.val) + arc.weight
      omega
    refine ⟨by omega, hlt, hI.frame.step hby
      (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
      (fun j => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl),
      by wram_simp [hI.t0_eq], by wram_simp, hI.cur_eq, hI.mono, hI.ge_exact,
      fun e arc' he hopt' => ?_⟩
    by_cases hee : e = e₀
    · subst hee
      rw [hopt, Option.some.injEq] at hopt'
      subst arc'
      have := hI.mono arc.src
      change esDistOf n base z' arc.dst ≤ _
      omega
    · exact hI.relaxed e arc' (by have : e.val ≠ ei := Fin.val_ne_of_ne hee; omega) hopt'

private theorem esFinRelaxBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z z' : Data rES}
    {k ei : ℕ} (hlt : ei < mCap)
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hI : ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k
      ei z') :
    ∃ z₁, ExecWithin w esFinRelaxBody z' z₁ 20 ∧
      ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z
        k (ei + 1) z₁ := by
  let e₀ : Fin mCap := ⟨ei, hlt⟩
  cases hopt : s'.edges e₀ with
  | none =>
    have hm0 := hI.frame.graph.edges_match e₀
    rw [hopt] at hm0
    refine WP.exists_execWithin (WP.bounded hI.frame.bounded ?_)
    wram_exec [esFinRelaxBody, hI.frame.baseRegs.regs_actBase, hI.frame.baseRegs.regs_zeroP,
      hI.frame.baseRegs.regs_oneP, hI.t2_eq,
      show z'.mem (base + (13 * n + 1) + 3 * mCap + ei) = 0 from hm0]
    · intro hby
      refine ⟨by omega, hlt, hI.frame.step hby
        (esBaseRegs_of_eq hI.frame.baseRegs (fun i _ _ => by wram_simp))
        (fun j => by simp (disch := decide) only [set_regs_fFib]) (fun _ _ => rfl),
        by wram_simp [hI.t0_eq], by wram_simp, hI.cur_eq, hI.mono, hI.ge_exact,
        fun e arc he hopt' => ?_⟩
      by_cases hee : e = e₀
      · subst hee
        rw [hopt] at hopt'
        cases hopt'
      · exact hI.relaxed e arc (by have : e.val ≠ ei := Fin.val_ne_of_ne hee; omega) hopt'
  | some arc =>
    exact esFinRelaxBody_some_step hSpace hVal hlt hD_s hpos_s' hdl hI hopt

private theorem esFinRelaxRound_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES} {k : ℕ}
    (hD_s : s'.capD = capD) (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (ht0 : z.regs esT0 = k)
    (hcur : ∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v)
    (hdl : ∀ v : Fin n, esDistOf n base z v ≤ capD + 1)
    (hge : ∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z v)
    (hcomp : ∀ v d, WeightedReach s' v d → d ≤ k → esDistOf n base z v ≤ d) :
    ∃ z', ExecWithin w esFinRelaxRound z z' (22 * mCap + 5) ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z' ∧
      z'.regs esT0 = k ∧
      (∀ v : Fin n, esInCurOf n base z' v = esInHeadOf n base z' v) ∧
      (∀ v : Fin n, esDistOf n base z' v ≤ capD + 1) ∧
      (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z' v) ∧
      (∀ v d, WeightedReach s' v d → d ≤ k + 1 → esDistOf n base z' v ≤ d) := by
  let I2 := ESFinRelaxInnerInv n mCap capD WMax w base source s' loaded inLists outLists x z k
  have hloop2 := esCountLoop_exec (w := w) (rIdx := esT2) (rLim := esMCap)
    (body := esFinRelaxBody) (N := mCap) (stepT := 20) (I := I2)
    (fun _ _ hI => ⟨hI.le_mCap, hI.t2_eq, hI.frame.baseRegs.regs_mCap⟩)
    (fun _ _ hI hlt => esFinRelaxBody_step hSpace hVal hlt hD_s hpos_s' hdl hI)
  have hwp2 : WP w esFinRelaxRound z fun y t => t ≤ 22 * mCap + 5 ∧ I2 mCap y := by
    refine WP.bounded hFz.bounded ?_
    wram_exec [esFinRelaxRound, hFz.baseRegs.regs_zeroP]
    · refine WP.name fun z₀ hz₀ => ?_
      have hI0 : I2 0 z₀ := by
        subst hz₀
        exact ⟨Nat.zero_le mCap, hFz.set esT2 0 (by decide) (hVal.of_le (by omega)),
          by wram_simp [ht0], by wram_simp, hcur, fun _ => le_rfl, hge, fun _ _ h => by omega⟩
      obtain ⟨y, hl_ex, hIy⟩ := hloop2 0 z₀ hI0
      exact WP.of_execWithin hl_ex fun _ => ⟨by omega, hIy⟩
  obtain ⟨y, t, he, ht, hIy⟩ := hwp2
  refine ⟨y, he.mono ht, hIy.frame, hIy.t0_eq, hIy.cur_eq,
    fun v => (hIy.mono v).trans (hdl v), hIy.ge_exact, fun v d hr hdle => ?_⟩
  cases hr with
  | refl => exact (hIy.mono s'.source).trans (hcomp s'.source 0 .refl (Nat.zero_le k))
  | @step a _ d₀ eid arc ha hopt hsrc hdst hwp _ =>
    have ha_le := hcomp a d₀ ha (by omega)
    have hr_e := hIy.relaxed eid arc eid.isLt hopt
    rw [hsrc, hdst] at hr_e
    omega

private structure ESFinAlignInv (n mCap capD WMax w base : ℕ) (source : Fin n)
    (s' : DecrementalSSSPState n mCap) (loaded : Finset (Fin mCap))
    (inLists outLists : Fin n → List (Fin mCap)) (x : Data rES)
    (k : ℕ) (z' : Data rES) : Prop where
  le_n : k ≤ n
  frame : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z'
  t0_eq : z'.regs esT0 = k
  dist_exact : ∀ v : Fin n, esDistOf n base z' v = exactTruncatedDist s' v
  cur_unaligned : ∀ v : Fin n, k ≤ v.val → esInCurOf n base z' v = esInHeadOf n base z' v
  cur_aligned : ∀ v : Fin n, v.val < k → ∃ pre suf : List (Fin mCap),
    inLists v = pre ++ suf ∧ IndList (esInNextOf n mCap base z') (esInCurOf n base z' v) suf ∧
    (∀ e ∈ pre, ∀ arc, s'.edges e = some arc →
      esDistOf n base z' v < esDistOf n base z' arc.src + arc.weight) ∧
    (v ≠ s'.source → esDistOf n base z' v ≤ capD →
      ∃ e rest arc, suf = e :: rest ∧ s'.edges e = some arc ∧
        esDistOf n base z' arc.src + arc.weight = esDistOf n base z' v)

private theorem ESFinAlignInv.skip {n mCap capD WMax w base : ℕ} {source : Fin n}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' y : Data rES}
    {k : ℕ} (hkn : k < n)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z')
    (hby : y.Bounded w) (hmy : y.mem = z'.mem) (hbry : ESBaseRegs n mCap capD source base y)
    (ht0y : y.regs esT0 = k + 1)
    (hfry : ∀ j : Fin FibonacciHeap.rFib, y.regs (fFib j) = z'.regs (fFib j))
    (hsk : (⟨k, hkn⟩ : Fin n) = s'.source ∨ capD < esDistOf n base z' ⟨k, hkn⟩) :
    ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) y := by
  let v₀ : Fin n := ⟨k, hkn⟩
  refine ⟨hkn, hI.frame.step hby hbry hfry (fun a _ => congrFun hmy a),
    ht0y, fun v => (congrFun hmy _).trans (hI.dist_exact v),
    fun v hv => by
      change y.mem (base + (11 * n + 1) + v.val) = y.mem (base + (10 * n + 1) + v.val)
      rw [hmy]
      exact hI.cur_unaligned v (by omega), fun v hv => ?_⟩
  have hny : esInNextOf n mCap base y = esInNextOf n mCap base z' :=
    funext fun e => congrFun hmy _
  have hdy : esDistOf n base y = esDistOf n base z' := funext fun u => congrFun hmy _
  by_cases hvk : v.val = k
  · have hv0 : v = v₀ := Fin.ext hvk
    subst hv0
    refine ⟨[], inLists v₀, by simp, by
        rw [hny, show esInCurOf n base y v₀ = esInCurOf n base z' v₀ from congrFun hmy _,
          hI.cur_unaligned v₀ le_rfl]
        exact hI.frame.graph.in_ind v₀,
      by simp, fun h1 h2 => by
        rw [hdy] at h2
        rcases hsk with h | hgt
        · exact absurd h h1
        · dsimp only [v₀] at h2
          omega⟩
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hI.cur_aligned v (by omega)
    exact ⟨pre, suf, hsp, by
        rw [hny, show esInCurOf n base y v = esInCurOf n base z' v from congrFun hmy _]
        exact hind,
      fun e he arc h => hdy ▸ hpre e he arc h, fun h1 h2 => hdy ▸ hpar h1 (hdy ▸ h2)⟩

private theorem esFinAlignBody_scan_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' z_a : Data rES}
    {k : ℕ} (hkn : k < n) (hD_s : s'.capD = capD)
    (htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight)
    (htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z')
    (hvs : (⟨k, hkn⟩ : Fin n) ≠ s'.source)
    (hltD : esDistOf n base z' ⟨k, hkn⟩ < capD + 1)
    (hba : z_a.Bounded w) (hbra : ESBaseRegs n mCap capD source base z_a)
    (hfr_a : ∀ j : Fin FibonacciHeap.rFib, z_a.regs (fFib j) = z'.regs (fFib j))
    (hma : z_a.mem = z'.mem) (ht0a : z_a.regs esT0 = k)
    (ht2a : z_a.regs esT2 = esDistOf n base z' ⟨k, hkn⟩) :
    ∃ z_s t_s z₁,
      ExecWithin w esScanInCurCode z_a z_s t_s ∧
      ExecWithin w (ram_exact[ esT0 ← esT0 + esOneP ] : Code .exact rES) z_s z₁ 1 ∧
      ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) z₁ ∧
      t_s ≤ 28 + esInCredit * (inLists ⟨k, hkn⟩).length := by
  let v₀ : Fin n := ⟨k, hkn⟩
  have hGa : ESGraphInv n mCap WMax base s' loaded inLists outLists z_a :=
    esGraph_of_fib (x := z') (fun _ _ => congrFun hma _) hI.frame.graph
  obtain ⟨z_s, t_s, pre', suf', hsc_ex, hbs, hbrs, _, hts0, _, hts3, hfibs_r, hms,
    hsp', hind', _, hpot_s, hpre', ht30, ht3ne⟩ :=
    esScanInCurCode_exec hVal v₀ hba hbra hGa
      (fun v => by
        rw [show esDistOf n base z_a v = esDistOf n base z' v from congrFun hma _,
          hI.dist_exact v, ← hD_s]
        exact exactTruncatedDist_le s' v)
      ht0a (by
        rw [show esDistOf n base z_a v₀ = esDistOf n base z' v₀ from congrFun hma _]
        exact ht2a)
      (by simp : inLists v₀ = [] ++ inLists v₀)
      (by rw [show esInNextOf n mCap base z_a = esInNextOf n mCap base z' from
            funext fun e => congrFun hma _,
          show esInCurOf n base z_a v₀ = esInCurOf n base z' v₀ from congrFun hma _,
          hI.cur_unaligned v₀ le_rfl]
          exact hI.frame.graph.in_ind v₀) (by simp)
  have hinc_wp : WP w (ram_exact[ esT0 ← esT0 + esOneP ] : Code .exact rES) z_s fun z₁ t =>
      t ≤ 1 ∧ z₁ = z_s.set esT0 (k + 1) ∧ z₁.Bounded w := by
    refine WP.bounded hbs ?_
    wram_exec [hbrs.regs_oneP, hts0]
    · intro hby
      exact ⟨le_rfl, rfl, hby⟩
  obtain ⟨z₁, t_inc, hinc_ex, ht_inc, hz₁, hby⟩ := hinc_wp
  subst hz₁
  have hmem_s (a : ℕ) (hne : a ≠ base + (11 * n + 1) + k) : z_s.mem a = z'.mem a :=
    (hms a hne).trans (congrFun hma a)
  have hds : ∀ v, esDistOf n base z_s v = exactTruncatedDist s' v := fun v =>
    (hmem_s _ (by have := v.isLt; omega)).trans (hI.dist_exact v)
  have hne0 : z_s.regs esT3 ≠ 0 := fun h0 => by
    have hpre_all : pre' = inLists v₀ := by simpa [ht30 h0] using hsp'.symm
    obtain ⟨e, he, arc, hopt, htight⟩ := htight_ex v₀ hvs
      (by rw [← hI.dist_exact v₀]; dsimp only [v₀]; omega)
    have hstr := hpre' e (hpre_all.symm ▸ he) arc hopt
    rw [hds, hds] at hstr
    omega
  refine ⟨z_s, t_s, z_s.set esT0 (k + 1), hsc_ex, hinc_ex.mono ht_inc,
    ⟨hkn, hI.frame.step hby (esBaseRegs_of_eq hbrs (fun i _ _ => by wram_simp))
      (fun j => by simp (disch := decide) only [set_regs_fFib]; exact (hfibs_r j).trans (hfr_a j))
      (fun a ha => hmem_s a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)),
      by wram_simp, hds, fun v hv => by
        have hvlt := v.isLt
        change z_s.mem (base + (11 * n + 1) + v.val) = z_s.mem (base + (10 * n + 1) + v.val)
        rw [hmem_s _ (by omega), hmem_s _ (by omega)]
        exact hI.cur_unaligned v (by omega),
      fun v hv => ?_⟩, by dsimp only [v₀] at hpot_s; omega⟩
  by_cases hvk : v.val = k
  · have hv0 : v = v₀ := Fin.ext hvk
    subst hv0
    refine ⟨pre', suf', hsp', hind', hpre', fun _ _ => ?_⟩
    obtain ⟨e, rest, arc, hsuf, hopt, hle⟩ := ht3ne hne0
    have htr := htri e arc hopt
    have hm := hI.frame.graph.edges_match e
    rw [hopt] at hm
    have hdst : arc.dst = v₀ := Fin.ext (hm.right.right.right.left.symm.trans
      ((hI.frame.graph.in_mem v₀ e).mp (by rw [hsp', hsuf]; simp)).right)
    rw [hdst] at htr
    change esDistOf n base z_s arc.src + arc.weight ≤ esDistOf n base z_s v₀ at hle
    rw [hds, hds] at hle
    exact ⟨e, rest, arc, hsuf, hopt, by
      change esDistOf n base z_s arc.src + arc.weight = esDistOf n base z_s v₀
      rw [hds, hds]
      omega⟩
  · obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hI.cur_aligned v (by omega)
    have hcv : esInCurOf n base z_s v = esInCurOf n base z' v := hmem_s _ (by omega)
    have hnv : esInNextOf n mCap base z_s = esInNextOf n mCap base z' :=
      memSlice_eq fun a h1 _ => hmem_s a (by omega)
    refine ⟨pre, suf, hsp, by
        change IndList (esInNextOf n mCap base z_s) (esInCurOf n base z_s v) suf
        rw [hnv, hcv]
        exact hind,
      fun e he arc hopt => by
        change esDistOf n base z_s v < esDistOf n base z_s arc.src + arc.weight
        rw [hds, hds, ← hI.dist_exact, ← hI.dist_exact]
        exact hpre e he arc hopt,
      fun hvs' hle' => by
        change esDistOf n base z_s v ≤ capD at hle'
        rw [hds, ← hI.dist_exact] at hle'
        obtain ⟨e, rest, arc, hsuf, hopt, ht⟩ := hpar hvs' hle'
        exact ⟨e, rest, arc, hsuf, hopt, by
          change esDistOf n base z_s arc.src + arc.weight = esDistOf n base z_s v
          rw [hds, hds, ← hI.dist_exact, ← hI.dist_exact]
          exact ht⟩⟩

private theorem esFinAlignBody_step {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z' : Data rES}
    {k : ℕ} (hkn : k < n) (hsrc_s : s'.source = source) (hD_s : s'.capD = capD)
    (htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight)
    (htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v)
    (hI : ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x k z') :
    ∃ z₁ t₁, ExecWithin w esFinAlignBody z' z₁ t₁ ∧
      ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x (k + 1) z₁ ∧
      t₁ ≤ 43 + esInCredit * (inLists ⟨k, hkn⟩).length := by
  let v₀ : Fin n := ⟨k, hkn⟩
  have hbr' := hI.frame.baseRegs
  refine WP.bounded hI.frame.bounded ?_
  by_cases hvs : v₀ = s'.source
  · have hvs_v : k = source.val := by rw [← hsrc_s]; exact congrArg Fin.val hvs
    wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_zeroP, hbr'.regs_oneP, hI.t0_eq, hvs_v]
    · intro hby
      exact ⟨hI.skip hkn hby rfl (esBaseRegs_of_eq hbr' (fun i _ _ => by wram_simp))
        (by wram_simp [hvs_v]) (fun j => by simp (disch := decide) only [set_regs_fFib])
        (Or.inl hvs), by omega⟩
  · have hvs_v : k ≠ source.val := fun h => hvs (Fin.ext (by simp [v₀, hsrc_s, h]))
    have hdv_m : z'.mem (base + (9 * n + 1) + k) = esDistOf n base z' v₀ := rfl
    by_cases hltD : esDistOf n base z' v₀ < capD + 1
    · wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_distBase, hbr'.regs_capD,
        hbr'.regs_oneP, hI.t0_eq, hvs_v, hdv_m, hltD]
      · refine WP.name fun z_a hz_a => ?_
        have hba : z_a.Bounded w := by
          subst hz_a
          have := hI.frame.bounded
          wram_bounded
          all_goals first | exact hSpace.of_le (by unfold evenShiloachSpace; omega)
                          | exact hVal.of_le (by omega)
        obtain ⟨z_s, t_s, z₁, hsc_ex, hinc_ex, hI₁, ht_s⟩ :=
          esFinAlignBody_scan_step hVal hkn hD_s htri htight_ex hI hvs hltD hba
            (esBaseRegs_of_eq hbr' (fun i _ _ => by subst hz_a; wram_simp))
            (fun j => by subst hz_a; simp (disch := decide) only [set_regs_fFib])
            (by subst hz_a; rfl) (by subst hz_a; wram_simp [hI.t0_eq])
            (by subst hz_a; wram_simp [esDistOf, v₀])
        exact WP.of_execWithin hsc_ex (WP.of_execWithin hinc_ex fun _ => ⟨hI₁, by omega⟩)
    · wram_exec [esFinAlignBody, hbr'.regs_src, hbr'.regs_distBase, hbr'.regs_capD,
        hbr'.regs_oneP, hbr'.regs_zeroP, hI.t0_eq, hvs_v, hdv_m, hltD]
      · intro hby
        exact ⟨hI.skip hkn hby rfl (esBaseRegs_of_eq hbr' (fun i _ _ => by wram_simp))
          (by wram_simp) (fun j => by simp (disch := decide) only [set_regs_fFib])
          (Or.inr (by dsimp only [v₀] at hltD; omega)), by omega⟩

private theorem esFinAlignLoop_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x z : Data rES}
    (hsrc_s : s'.source = source) (hD_s : s'.capD = capD)
    (hpos_s' : ∀ eid a, s'.edges eid = some a → 0 < a.weight)
    (hFz : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z)
    (hdist_ex : ∀ v : Fin n, esDistOf n base z v = exactTruncatedDist s' v)
    (hcur_hd : ∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v) :
    ∃ y t, ExecWithin w esFinAlignLoop z y t ∧
      ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x y ∧
      ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) y ∧
      t ≤ 48 * n + esInCredit * mCap + 10 := by
  have htri : ∀ e arc, s'.edges e = some arc →
      exactTruncatedDist s' arc.dst ≤ exactTruncatedDist s' arc.src + arc.weight := by
    intro e arc hopt
    by_cases hle : exactTruncatedDist s' arc.src + arc.weight ≤ s'.capD
    · exact exactTruncatedDist_le_of_weightedReach
        (WeightedReach.step e arc (weightedReach_exactTruncatedDist (by omega)) hopt rfl rfl
          (hpos_s' e arc hopt) hle)
    · have := exactTruncatedDist_le s' arc.dst
      omega
  have htight_ex : ∀ v : Fin n, v ≠ s'.source → exactTruncatedDist s' v ≤ capD →
      ∃ e ∈ inLists v, ∃ arc, s'.edges e = some arc ∧
        exactTruncatedDist s' arc.src + arc.weight = exactTruncatedDist s' v := by
    intro v hvs hle
    have hrv := weightedReach_exactTruncatedDist (s := s') (v := v) (by rw [hD_s]; exact hle)
    generalize hdv : exactTruncatedDist s' v = dv at hrv
    cases hrv with
    | refl => exact absurd rfl hvs
    | @step u _ d₀ eid arc hru hopt hsrc hdst _ _ =>
      have hm := hFz.graph.edges_match eid
      rw [hopt] at hm
      have hin_e : eid ∈ inLists v :=
        (hFz.graph.in_mem v eid).mpr ⟨hm.left, by rw [hm.right.right.right.left, hdst]⟩
      have hdu_le := exactTruncatedDist_le_of_weightedReach hru
      have htr := htri eid arc hopt
      rw [hsrc, hdst] at htr
      exact ⟨eid, hin_e, arc, hopt, by rw [hsrc]; omega⟩
  let I3 := ESFinAlignInv n mCap capD WMax w base source s' loaded inLists outLists x
  have hloop3 : ∀ k z', I3 k z' → ∃ y t', ExecWithin w (Code.loop (.lt esT0 esN) esFinAlignBody)
      z' y t' ∧ I3 n y ∧
      t' ≤ 48 * (n - k) + esInCredit * (∑ v ∈ Finset.univ.filter (fun v : Fin n => k ≤ v.val),
        (inLists v).length) + 2 := by
    intro k
    induction hr : n - k generalizing k with
    | zero =>
      intro z' hI
      have hkn : k = n := by have := hI.le_n; omega
      subst hkn
      exact ⟨z', 2, .loop_exit (by simp [Cond.holds_lt, hI.t0_eq, hI.frame.baseRegs.regs_n]),
        hI, by omega⟩
    | succ d ih =>
      intro z' hI
      have hkn : k < n := by omega
      let v₀ : Fin n := ⟨k, hkn⟩
      obtain ⟨z₁, t₁, hs_ex, hI₁, ht₁⟩ := esFinAlignBody_step hSpace hVal hkn hsrc_s hD_s htri
        htight_ex hI
      obtain ⟨y, t₂, hr_ex, hIy, ht₂⟩ := ih (k + 1) (by omega) z₁ hI₁
      have hflt : Finset.univ.filter (fun v : Fin n => k ≤ v.val) =
          insert v₀ (Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, v₀]
        omega
      have hnm : v₀ ∉ Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val) := by simp [v₀]
      have hsum_step : (∑ v ∈ Finset.univ.filter (fun v : Fin n => k ≤ v.val),
        (inLists v).length) = (inLists v₀).length +
          ∑ v ∈ Finset.univ.filter (fun v : Fin n => k + 1 ≤ v.val), (inLists v).length := by
        rw [hflt, Finset.sum_insert hnm]
      refine ⟨y, t₁ + t₂ + 2,
        .loop_iter (by simp [Cond.holds_lt, hI.t0_eq, hI.frame.baseRegs.regs_n, hkn]) hs_ex hr_ex,
        hIy, ?_⟩
      dsimp only [v₀] at hsum_step
      rw [hsum_step, Nat.mul_add, Nat.mul_add]
      omega
  refine WP.bounded hFz.bounded ?_
  wram_exec [esFinAlignLoop, hFz.baseRegs.regs_zeroP]
  · refine WP.name fun z₀ hz₀ => ?_
    have hI0 : I3 0 z₀ := by
      subst hz₀
      exact ⟨Nat.zero_le n, hFz.set esT0 0 (by decide) (hVal.of_le (by omega)),
        by wram_simp, hdist_ex, fun v _ => hcur_hd v, fun _ hv => by omega⟩
    obtain ⟨y, t_l, hl_ex, hIy, htl⟩ := hloop3 0 z₀ hI0
    have hsum_le : ∑ v ∈ Finset.univ.filter (fun v : Fin n => 0 ≤ v.val),
      (inLists v).length ≤ mCap := by
      have : Finset.univ.filter (fun v : Fin n => 0 ≤ v.val) = Finset.univ := by ext; simp
      rw [this]
      exact sum_inLists_length_le hFz.graph
    refine WP.of_execWithin hl_ex fun _ =>
      ⟨hIy.frame, ⟨by rw [hIy.dist_exact, exactTruncatedDist_source],
          fun v => by rw [hIy.dist_exact, ← hD_s]; exact exactTruncatedDist_le s' v,
          fun e arc hopt => by rw [hIy.dist_exact, hIy.dist_exact]; exact htri e arc hopt,
          fun _ _ h => by simp [IndexedMinPQ.empty] at h,
          fun v => by
            obtain ⟨pre, suf, hsp, hind, hpre, hpar⟩ := hIy.cur_aligned v v.isLt
            exact ⟨pre, suf, hsp, hind, hpre, fun h1 _ h3 => hpar h1 h3⟩⟩, ?_⟩
    have := Nat.mul_le_mul_left esInCredit hsum_le
    omega

private theorem esFinalize_potential_le {n mCap capD WMax w base : ℕ}
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {y : Data rES}
    (hlock : y.regs esLocked = 1) (hpf0 : FibonacciHeap.potential (y.comap fFib) = 0)
    (hfib : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n) (y.comap fFib))
    (hG : ESGraphInv n mCap WMax base s' loaded inLists outLists y)
    (hR : ESRepairInv n mCap capD base s' inLists (IndexedMinPQ.empty n) y) :
    evenShiloachPotential n mCap capD base y ≤
      (esVertCredit n * n + (esOutCredit n + 3 * esInCredit) * mCap) * (capD + 1) := by
  rw [esPotential_eq_locked hlock hfib hG.in_ind hG.out_ind, hpf0,
    IndexedMinPQ.dom_empty, Finset.card_empty]
  have hv_le : ∑ v : Fin n, (capD + 1 - esDistOf n base y v) ≤ n * (capD + 1) :=
    (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans (by simp)
  have ho_le : ∑ v : Fin n, (outLists v).length * (capD + 1 - esDistOf n base y v) ≤
      mCap * (capD + 1) := by
    calc _ ≤ ∑ v : Fin n, (outLists v).length * (capD + 1) :=
          Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (∑ v : Fin n, (outLists v).length) * (capD + 1) := (Finset.sum_mul ..).symm
      _ ≤ mCap * (capD + 1) := Nat.mul_le_mul_right _ (sum_outLists_length_le hG)
  have hi_le : ∑ v : Fin n, (2 * (inLists v).length * (capD + 1 - esDistOf n base y v) +
      (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length) ≤
      3 * mCap * (capD + 1) := by
    have hterm : ∀ v : Fin n,
        2 * (inLists v).length * (capD + 1 - esDistOf n base y v) +
        (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length ≤
        3 * (inLists v).length * (capD + 1) := fun v => by
      obtain ⟨pre, suf, hsp, hind, _, _⟩ := hR.cur_split v
      have hw : (walkList (esInNextOf n mCap base y) mCap (esInCurOf n base y v)).length =
          suf.length := hind.walkList_mCap ▸ rfl
      have hsl : suf.length ≤ (inLists v).length := by rw [hsp, List.length_append]; omega
      have h2 := Nat.mul_le_mul_left (2 * (inLists v).length)
        (Nat.sub_le (capD + 1) (esDistOf n base y v))
      have h1 := hsl.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos capD))
      rw [hw]
      nlinarith
    calc _ ≤ ∑ v : Fin n, 3 * (inLists v).length * (capD + 1) :=
          Finset.sum_le_sum fun v _ => hterm v
      _ = 3 * (∑ v : Fin n, (inLists v).length) * (capD + 1) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ 3 * mCap * (capD + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sum_inLists_length_le hG))
  have hm1 := Nat.mul_le_mul_left (esVertCredit n) hv_le
  have hm2 := Nat.mul_le_mul_left (esOutCredit n) ho_le
  have hm3 := Nat.mul_le_mul_left esInCredit hi_le
  nlinarith

private theorem esFinalize_init_relax0 {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    {s' : DecrementalSSSPState n mCap} {loaded : Finset (Fin mCap)}
    {inLists outLists : Fin n → List (Fin mCap)} {x x₁ : Data rES}
    (hsrc_s' : s'.source = source) (hD_s' : s'.capD = capD)
    (hFx₁ : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₁)
    (hx₁_dist : ∀ v : Fin n, esDistOf n base x₁ v = capD + 1)
    (hx₁_cur : ∀ v : Fin n, esInCurOf n base x₁ v = esInHeadOf n base x₁ v) :
    let x₂ := ((x₁.set esT1 (base + (9 * n + 1) + source.val)).write
      (base + (9 * n + 1) + source.val) 0).set esT0 0
    ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x₂ ∧
    x₂.regs esT0 = 0 ∧
    (∀ v : Fin n, esInCurOf n base x₂ v = esInHeadOf n base x₂ v) ∧
    (∀ v : Fin n, esDistOf n base x₂ v ≤ capD + 1) ∧
    (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base x₂ v) ∧
    (∀ v d, WeightedReach s' v d → d ≤ 0 → esDistOf n base x₂ v ≤ d) := by
  intro x₂
  have hd_eq : ∀ v : Fin n, esDistOf n base x₂ v = if v = source then 0 else capD + 1 := fun v => by
    simp only [esDistOf, x₂]
    by_cases hv : v = source
    · subst hv
      simp only [↓reduceIte, Data.set_mem, Data.write_mem, Function.update_self]
    · have hne : v.val ≠ source.val := Fin.val_ne_of_ne hv
      simp only [hv, ↓reduceIte, Data.set_mem, Data.write_mem,
        Function.update_of_ne
          (by omega : base + (9 * n + 1) + v.val ≠ base + (9 * n + 1) + source.val)]
      exact hx₁_dist v
  have hbx₂ : x₂.Bounded w := by
    have := hFx₁.bounded
    dsimp only [x₂]
    wram_bounded
    all_goals exact hSpace.of_le (by unfold evenShiloachSpace; omega)
  refine ⟨hFx₁.step hbx₂
    (esBaseRegs_of_eq hFx₁.baseRegs (fun i _ _ => by dsimp only [x₂]; wram_simp))
    (fun j => by dsimp only [x₂]; simp (disch := decide) only [set_regs_fFib, write_regs_fFib])
    (fun a ha => by dsimp only [x₂]; rcases ha with h | ⟨h1, h2⟩ | h <;> wram_simp),
    by dsimp only [x₂]; wram_simp, fun v => by
      simp only [esInCurOf, esInHeadOf, x₂]
      wram_simp [show x₁.mem (base + (11 * n + 1) + v.val) =
        x₁.mem (base + (10 * n + 1) + v.val) from hx₁_cur v],
    fun v => by rw [hd_eq]; split_ifs <;> omega,
    fun v => by
      rw [hd_eq]
      split_ifs with hv
      · subst hv
        rw [← hsrc_s', exactTruncatedDist_source]
      · rw [← hD_s']
        exact exactTruncatedDist_le s' v,
    fun v d hr hd0 => by
      cases hr with
      | refl => rw [hd_eq]; simp [hsrc_s']
      | step _ _ _ _ _ _ hwp _ => omega⟩

private theorem esFinalizeCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES}
    (hinv : ESInv n mCap capD WMax w base source s x) (hval : decrementalValid WMax s .finalize) :
    ∃ y t, ExecWithin w esFinalizeCode x y t ∧
    ESInv n mCap capD WMax w base source { s with locked := true } y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    t + 10 + evenShiloachPotential n mCap capD base y ≤
    evenShiloachCharge s .finalize + evenShiloachPotential n mCap capD base x := by
  obtain ⟨hb, hsrc_s, hD_s, hbr, hfib, _, loaded, inLists, outLists, hG, hU, _⟩ := hinv
  have hlock_s : s.locked = false := hval
  have hpf_zero : FibonacciHeap.potential (x.comap fFib) = 0 := (hU hlock_s).right
  let s' : DecrementalSSSPState n mCap := { s with locked := true }
  have hsrc_s' : s'.source = source := hsrc_s
  have hD_s' : s'.capD = capD := hD_s
  have hG_s' : ESGraphInv n mCap WMax base s' loaded inLists outLists x :=
    ⟨hG.in_ind, hG.out_ind, hG.in_mem, hG.out_mem, hG.loaded_bounds, hG.edges_match⟩
  have hpos_s' : ∀ eid arc, s'.edges eid = some arc → 0 < arc.weight := fun eid arc hopt => by
    have hm := hG_s'.edges_match eid
    rw [hopt] at hm
    have h1 := (hG_s'.loaded_bounds eid hm.left).right.right.left
    have h2 := hm.right.right.right.right
    omega
  have hFinF_x : ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x x :=
    ⟨hb, hbr, fun _ => rfl, hfib, hG_s', Modifies.refl _ _⟩
  obtain ⟨x₁, hx₁_ex, hFx₁, hx₁_dist, hx₁_cur⟩ := esFinInitLoop_exec hSpace hVal hFinF_x
  let RelaxInv (k : ℕ) (z : Data rES) : Prop :=
    k ≤ capD ∧ ESFinFrame n mCap capD WMax w base source s' loaded inLists outLists x z ∧
    z.regs esT0 = k ∧
    (∀ v : Fin n, esInCurOf n base z v = esInHeadOf n base z v) ∧
    (∀ v : Fin n, esDistOf n base z v ≤ capD + 1) ∧
    (∀ v : Fin n, exactTruncatedDist s' v ≤ esDistOf n base z v) ∧
    (∀ v d, WeightedReach s' v d → d ≤ k → esDistOf n base z v ≤ d)
  have hrounds := esCountLoop_exec (w := w) (rIdx := esT0) (rLim := esCapD)
    (body := ram_exact[⟪esFinRelaxRound⟫; esT0 ← esT0 + esOneP])
    (N := capD) (stepT := 22 * mCap + 6) (I := RelaxInv)
    (fun _ _ hI => ⟨hI.left, hI.right.right.left, hI.right.left.baseRegs.regs_capD⟩)
    (fun k z ⟨_, hFz, ht0, hcur, hdl, hge, hcomp⟩ hkD => by
      obtain ⟨z₁, hr_ex, hF1, ht01, hc1, hd1, hge1, hcomp1⟩ :=
        esFinRelaxRound_exec hSpace hVal hD_s' hpos_s' hFz ht0 hcur hdl hge hcomp
      let z₂ := z₁.set esT0 (k + 1)
      have hinc : ExecWithin w (ram_exact[esT0 ← esT0 + esOneP] : Code .exact rES) z₁ z₂ 1 := by
        dsimp only [z₂]
        wram_exec [ht01, hF1.baseRegs.regs_oneP]
      exact ⟨z₂, (hr_ex.seq hinc).mono (by omega), hkD,
        hF1.set esT0 (k + 1) (by decide) (hVal.of_le (by omega)),
        by simp [z₂], hc1, hd1, hge1, hcomp1⟩)
  refine WP.bounded hb ?_
  wram_exec [esFinalizeCode]
  · refine WP.of_execWithin hx₁_ex ?_
    wram_exec [hFx₁.baseRegs.regs_distBase, hFx₁.baseRegs.regs_src, hFx₁.baseRegs.regs_zeroP]
    · refine WP.name fun x₂ hx₂ => ?_
      have hI0 : RelaxInv 0 x₂ := by
        subst hx₂
        exact ⟨Nat.zero_le capD, esFinalize_init_relax0 hSpace hsrc_s' hD_s' hFx₁ hx₁_dist hx₁_cur⟩
      obtain ⟨x₃, hr_ex, ⟨_, hF3, _, hc3, hd3, hge3, hcomp3⟩⟩ := hrounds 0 x₂ hI0
      have hex3 : ∀ v : Fin n, esDistOf n base x₃ v = exactTruncatedDist s' v := fun v => by
        have h1 := hge3 v
        have h2 := hd3 v
        by_cases hle : exactTruncatedDist s' v ≤ capD
        · have h3 := hcomp3 v _ (weightedReach_exactTruncatedDist (by rw [hD_s']; exact hle)) hle
          omega
        · have := exactTruncatedDist_le s' v
          omega
      refine WP.of_execWithin hr_ex ?_
      obtain ⟨x₄, t_al, hal_ex, hF4, hR4, htal⟩ :=
        esFinAlignLoop_exec hSpace hVal hsrc_s' hD_s' hpos_s' hF3 hex3 hc3
      apply WP.seq
      refine WP.of_execWithin hal_ex ?_
      wram_exec [hF4.baseRegs.regs_oneP]
      · intro hby
        have hbr_y : ESBaseRegs n mCap capD source base (x₄.set esLocked 1) :=
          esBaseRegs_of_eq hF4.baseRegs (fun i _ _ => by wram_simp)
        have hfib_y : FibonacciHeap.FibInv n capD w base (IndexedMinPQ.empty n)
            ((x₄.set esLocked 1).comap fFib) :=
          fibInv_of_es_mem_regs (x := x₄) hby (fun j _ => set_regs_fFib (by decide) j)
            (fun _ _ => rfl) hF4.fib
        have hG_y : ESGraphInv n mCap WMax base s' loaded inLists outLists (x₄.set esLocked 1) :=
          esGraph_of_fib (x := x₄) (fun _ _ => rfl) hF4.graph
        have hpf0 : FibonacciHeap.potential ((x₄.set esLocked 1).comap fFib) = 0 :=
          (FibonacciHeap.potential_supported fun j _ => by
            simp (disch := decide) only [Data.comap, Function.comp_apply, set_regs_fFib,
              hF4.fibRegs]).trans hpf_zero
        have hpot_y := esFinalize_potential_le (by simp) hpf0 hfib_y hG_y
          ⟨hR4.dist_source, hR4.dist_le, hR4.tri, hR4.q_spec, hR4.cur_split⟩
        refine ⟨⟨hby, hsrc_s, hD_s, hbr_y, hfib_y, by simp, loaded, inLists, outLists, hG_y,
          by simp, fun _ => ⟨hR4.dist_source, hR4.dist_le, hR4.tri, hR4.q_spec,
            hR4.cur_split⟩⟩,
          hF4.mod, ?_⟩
        simp only [evenShiloachCharge, hD_s, Nat.sub_zero]
        nlinarith
private theorem esDispatchCode_exec {n mCap capD WMax w base : ℕ} {source : Fin n}
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (o : DecrementalSSSPOp n mCap)
    (hinv : ESInv n mCap capD WMax w base source s x)
    (hval : decrementalValid WMax s o) (harg : evenShiloachArgMatch o x.regs) :
    ∃ y m, Exec w esDispatchCode x y m ∧
    evenShiloachDecode o y.regs = some ((decrementalSSSPSpec n mCap WMax).stepFn s o).snd ∧
    ESInv n mCap capD WMax w base source ((decrementalSSSPSpec n mCap WMax).stepFn s o).fst y ∧
    Modifies (Block.mk base (evenShiloachSpace n mCap)).footprint x.mem y.mem ∧
    m + evenShiloachPotential n mCap capD base y ≤
    evenShiloachCharge s o + evenShiloachPotential n mCap capD base x := by
  have hcond (r : Fin rES) : (Cond.eq r esZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hinv.right.right.right.left.regs_zeroP]
  cases o with
  | queryDist v =>
    obtain ⟨ht2, ht1, ht0, hv⟩ := harg
    obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := esQueryDistCode_exec v hinv hval hv
    refine ⟨y, 2 + 1 + 1 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
      by simp [evenShiloachDecode, decrementalSSSPSpec, decrementalStep, hout], hinv_y,
        hm ▸ Modifies.refl _ _,
      by simp [evenShiloachCharge, hpot]⟩
  | loadEdge eid u v wt =>
    obtain ⟨ht2, ht1, ht0, h0, h1, h2, h3⟩ := harg
    obtain ⟨y, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esLoadEdgeCode_exec hVal eid u v wt hinv hval h0 h1 h2 h3
    refine ⟨y, m + 2 + 1 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_neg (mt (hcond esTag0).mp ht0) he)),
      rfl, hinv_y, hmod, by simp [evenShiloachCharge, hpot]; omega⟩
  | finalize =>
    obtain ⟨ht2, ht1, ht0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ := esFinalizeCode_exec hSpace hVal hinv hval
    refine ⟨y, m + 1 + 2 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_neg (mt (hcond esTag1).mp ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
      rfl, hinv_y, hmod, by omega⟩
  | deleteEdge eid =>
    obtain ⟨ht2, ht1, ht0, h0⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esDeleteEdgeCode_exec hSpace hVal eid hinv hval h0
    refine ⟨y, m + 2 + 2 + 1, Exec.branch_pos ((hcond esTag2).mpr ht2)
        (Exec.branch_neg (mt (hcond esTag1).mp ht1)
          (Exec.branch_neg (mt (hcond esTag0).mp ht0) he)),
      rfl, hinv_y, hmod, by simp [evenShiloachCharge]; omega⟩
  | increaseWeight eid newW =>
    obtain ⟨ht2, h0, h1⟩ := harg
    obtain ⟨y, t, ⟨m, hm, he⟩, hinv_y, hmod, hpot⟩ :=
      esIncreaseWeightCode_exec hSpace hVal eid newW hinv hval h0 h1
    refine ⟨y, m + 2, Exec.branch_neg (mt (hcond esTag2).mp ht2) he,
      rfl, hinv_y, hmod, by simp [evenShiloachCharge]; omega⟩

/-- **Headline 1A (`EvenShiloach` WordRAM Amortized Certificate + Worst-Case `O(1)` Query):**
For any `n`, `mCap`, `capD`, `WMax`, `source : Fin n`, `base`, and word width `w` admitting
the arena footprint (`evenShiloachSpace n mCap = 13 * n + 6 * mCap + 1`) and value envelope,
`evenShiloachSubroutine` realizes `decrementalSSSPSpec n mCap WMax` over `Basis.exact` (lifting
to `Basis.standard` via `.toStandard`) with `0` initial potential, `O(1)` edge loading, one-time
`O((n + mCap) · (capD + 1) · (log n + 1))` `finalize` preprocessing + potential fund, `O(log n)`
amortized `deleteEdge` / `increaseWeight` charge, and **worst-case `≤ 12` instructions** on every
`queryDist` call (`Modifies ∅`, `ΔΦ = 0`). -/
def evenShiloachImpl {n mCap capD WMax w base : ℕ} (source : Fin n)
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8)) :
    WordRAM.StateTransitionImpl evenShiloachSubroutine (decrementalSSSPSpec n mCap WMax) w base
      ![n, mCap, capD, source.val] (DecrementalSSSPState.empty n mCap capD source) :=
  WordRAM.StateTransitionImpl.ofFn (space := evenShiloachSpace n mCap) (spanTime := 22)
    (setupTime := 45)
    (initPotential := 0)
    (charge := evenShiloachCharge)
    (rep := ESInv n mCap capD WMax w base source)
    (potential := evenShiloachPotential n mCap capD base)
    (encode := evenShiloachEncode)
    (argMatch := evenShiloachArgMatch)
    (decode := evenShiloachDecode)
    (bounded := fun h => h.left)
    (arguments_fit := fun o hv i _ => esArguments_fit hVal o hv i)
    (encode_matches := esEncode_matches)
    (rep_supported := fun hreg hmem hb' h => esInv_supported hreg hmem hb' h)
    (potential_supported := fun hreg hmem _ => evenShiloachPotential_supported hreg hmem)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j <;> decide)
    (incCur_eval := esIncCur_eval)
    (span_exec := fun _ => esAllocSpan_exec hSpace)
    (setup_exec := esInitSetup_exec hSpace hVal)
    (step_exec := esDispatchCode_exec hSpace hVal)

section EvenShiloachInterface
variable {n mCap capD WMax w base : ℕ} (source : Fin n)
  (hSpace : Fits w (base + evenShiloachSpace n mCap))
  (hVal : Fits w (2 * capD + WMax + n + mCap + 8))

/-- Space footprint of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_space :
    (evenShiloachImpl source hSpace hVal).space = evenShiloachSpace n mCap := by rfl
/-- Span-allocation instruction bound (`22`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_spanTime :
    (evenShiloachImpl source hSpace hVal).spanTime = 22 := by rfl
/-- Setup instruction bound (`45`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_setupTime :
    (evenShiloachImpl source hSpace hVal).setupTime = 45 := by rfl
/-- Fresh-initialization instruction bound (`67`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_initTime :
    (evenShiloachImpl source hSpace hVal).initTime = 67 := by rfl
/-- Amortized per-operation charge of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_charge :
    (evenShiloachImpl source hSpace hVal).charge = evenShiloachCharge := by rfl
/-- Initial potential (`0`) of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_initPotential :
    (evenShiloachImpl source hSpace hVal).initPotential = 0 := by rfl
/-- Standalone argument encoder of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_encode :
    (evenShiloachImpl source hSpace hVal).encode = evenShiloachEncode := by rfl
/-- Inline argument-matching predicate of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_argMatch :
    (evenShiloachImpl source hSpace hVal).argMatch = evenShiloachArgMatch := by rfl
/-- Output register decoder of `evenShiloachImpl`. -/
@[simp] theorem evenShiloachImpl_decode :
    (evenShiloachImpl source hSpace hVal).decode = evenShiloachDecode := by rfl
/-- Canonical native `ResultType` layout for `DecrementalSSSPOp`. -/
@[expose] def evenShiloachResultType {n mCap : ℕ} : DecrementalSSSPOp n mCap → ResultType
  | .queryDist _ => .nat
  | _ => .unit
/-- Paid 1-instruction canonical `NativeResultRecoding` for standalone `Basis.standard`
`evenShiloachImpl` execution via `.toStandard.toAmortized` / `.toStandard.run_client_amortized`. -/
def evenShiloachResultRecoding :
    NativeResultRecoding (decrementalSSSPSpec n mCap WMax).Result .standard rES w
      (evenShiloachImpl source hSpace hVal).toStandard.decode
      (evenShiloachImpl source hSpace hVal).toStandard.rep
      (evenShiloachImpl source hSpace hVal).toStandard.potential :=
  NativeResultRecoding.ofCanonical esOut (fun _ => esOut) evenShiloachResultType
    (fun o => by cases o <;> rfl)
    (fun {s x} o a _ hd => by
      cases o with
      | queryDist _ => change some (x.regs esOut) = some a at hd; cases hd; rfl
      | _ => cases a; rfl)
/-- Instruction budget (`1`) of `evenShiloachResultRecoding`. -/
@[simp] theorem evenShiloachResultRecoding_time :
    (evenShiloachResultRecoding source hSpace hVal).time = 1 := by rfl
/-- Runtime readiness proof for `evenShiloachResultRecoding`, discharging the precondition of
`StateTransitionImpl.toAmortized` and `StateTransitionImpl.run_client_amortized`. -/
theorem evenShiloachResultRecoding_ready {s x o y m}
    (_hr : (evenShiloachImpl source hSpace hVal).toStandard.rep s x)
    (_hv : (decrementalSSSPSpec n mCap WMax).valid s o)
    (_harg : (evenShiloachImpl source hSpace hVal).toStandard.argMatch o x.regs)
    (_he : Exec w evenShiloachSubroutine.toStandard.code x y m) :
    (evenShiloachResultRecoding source hSpace hVal).ready o y := trivial
end EvenShiloachInterface

/-- **Headline 1A-Query (Worst-Case `O(1)` Read-Only `queryDist` Certificate):**
Every admissible `queryDist v` call on `evenShiloachImpl` executes in **exact `5 ≤ 12` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `exactTruncatedDist s v`. -/
theorem evenShiloach_queryDist_worstCase {n mCap capD WMax w base : ℕ} (source : Fin n)
    (hSpace : Fits w (base + evenShiloachSpace n mCap))
    (hVal : Fits w (2 * capD + WMax + n + mCap + 8))
    {s : DecrementalSSSPState n mCap} {x : Data rES} (v : Fin n)
    (hRep : (evenShiloachImpl source hSpace hVal).rep s x)
    (hValOp : (decrementalSSSPSpec n mCap WMax).valid s (.queryDist v))
    (hArg : (evenShiloachImpl source hSpace hVal).argMatch (.queryDist v) x.regs) :
    ∃ y k, Exec w evenShiloachSubroutine.code x y k ∧ k ≤ 12 ∧ y.mem = x.mem ∧
      (evenShiloachImpl source hSpace hVal).rep s y ∧
      (evenShiloachImpl source hSpace hVal).potential y =
        (evenShiloachImpl source hSpace hVal).potential x ∧
      (evenShiloachImpl source hSpace hVal).decode (.queryDist v) y.regs =
        some (exactTruncatedDist s v) := by
  have hcond (r : Fin rES) : (Cond.eq r esZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.right.right.right.left.regs_zeroP]
  obtain ⟨ht2, ht1, ht0, hv⟩ := hArg
  obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := esQueryDistCode_exec v hRep hValOp hv
  exact ⟨y, 5,
    Exec.branch_pos ((hcond esTag2).mpr ht2)
      (Exec.branch_pos ((hcond esTag1).mpr ht1) (Exec.branch_pos ((hcond esTag0).mpr ht0) he)),
    by omega, hm, hinv_y, hpot, by
      change evenShiloachDecode (.queryDist v) y.regs = some (exactTruncatedDist s v)
      simp [evenShiloachDecode, hout]⟩

/-! ## Part 2: Neiman-Solomon Fully Dynamic `(3/2)`-Approximate Matching on WordRAM -/

/-- Undirected simple graph edge `{u, v}` (`u ≠ v`) represented canonically with `lo < hi`. -/
structure UndirectedEdge (n : ℕ) where
  /-- Lower-index endpoint of the undirected edge. -/ lo : Fin n
  /-- Higher-index endpoint of the undirected edge. -/ hi : Fin n
  lt : lo < hi
  deriving DecidableEq, Repr

/-- Canonical undirected edge from two distinct vertices `u ≠ v`. -/
@[expose] def UndirectedEdge.mkUnordered {n : ℕ} (u v : Fin n) (h : u ≠ v) : UndirectedEdge n :=
  if hlt : u < v then ⟨u, v, hlt⟩ else ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩
private theorem UndirectedEdge.mkUnordered_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    UndirectedEdge.mkUnordered u v h = UndirectedEdge.mkUnordered v u h.symm := by
  by_cases h1 : u < v <;> by_cases h2 : v < u
  · exact absurd (lt_trans h1 h2) (lt_irrefl u)
  · simp [UndirectedEdge.mkUnordered, h1, h2]
  · simp [UndirectedEdge.mkUnordered, h1, h2]
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) h
private theorem UndirectedEdge.mkUnordered_eq_minmax {n : ℕ} {u v : Fin n} (h : u ≠ v)
    (hmin : min u v < max u v) : UndirectedEdge.mkUnordered u v h = ⟨min u v, max u v, hmin⟩ := by
  simp only [UndirectedEdge.mkUnordered]
  split_ifs with h1
  · congr 1 <;> [exact (min_eq_left h1.le).symm; exact (max_eq_right h1.le).symm]
  · have h2 : v ≤ u := not_lt.mp h1
    congr 1 <;> [exact (min_eq_right h2).symm; exact (max_eq_left h2).symm]

/-- Relational state of a dynamic simple graph together with a maintained matching `mate`
having no augmenting paths of length `1` or `3`. -/
structure DynamicMatchingState (n : ℕ) where
  /-- Current active undirected edge set. -/ edgeSet : Finset (UndirectedEdge n)
  /-- Maintained matching mate map (`none` if unmatched). -/ mate : Fin n → Option (Fin n)
  mate_symm : ∀ u v, mate u = some v → mate v = some u
  mate_irrefl : ∀ u, mate u ≠ some u
  mate_mem_edges : ∀ u v, (h : u < v) → mate u = some v → ⟨u, v, h⟩ ∈ edgeSet
  no_len1_aug : ∀ e ∈ edgeSet, (mate e.lo).isSome ∨ (mate e.hi).isSome
  no_len3_aug : ∀ u v, mate u = some v → ∀ fu fv, fu ≠ fv → (mate fu).isNone → (mate fv).isNone →
      (∀ h1 : min fu u < max fu u, ⟨min fu u, max fu u, h1⟩ ∈ edgeSet →
       ∀ h2 : min fv v < max fv v, ¬⟨min fv v, max fv v, h2⟩ ∈ edgeSet)

/-- Empty `n`-vertex dynamic matching state. -/
@[expose] def DynamicMatchingState.empty (n : ℕ) : DynamicMatchingState n where
  edgeSet := ∅
  mate _ := none
  mate_symm _ _ h := nomatch h
  mate_irrefl _ h := nomatch h
  mate_mem_edges _ _ _ h := nomatch h
  no_len1_aug _ h := nomatch h
  no_len3_aug _ _ h := nomatch h

private def bergeEdgeCharge {n : ℕ} (s : DynamicMatchingState n) (e : UndirectedEdge n)
    (u : Fin n) : ℕ :=
  if e.lo = u ∨ e.hi = u then
    if (s.mate e.lo).isSome ∧ (s.mate e.hi).isSome then 1 else 2
  else 0

private def bergeCharge {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (u : Fin n) : ℕ :=
  ∑ e ∈ M_opt, bergeEdgeCharge s e u

private theorem bergeCharge_sum_matched {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n => (s.mate u).isSome), bergeCharge s M_opt u =
      2 * M_opt.card := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  simp only [bergeCharge]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ M_opt, ∑ u ∈ matched, bergeEdgeCharge s e u = 2 := by
    intro e he
    have hne : e.lo ≠ e.hi := ne_of_lt e.lt
    have h1 := s.no_len1_aug e (hSub he)
    by_cases hlo : (s.mate e.lo).isSome <;> by_cases hhi : (s.mate e.hi).isSome
    · have hpair : ({e.lo, e.hi} : Finset (Fin n)) ⊆ matched := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [matched, hlo, hhi]
      rw [← Finset.sum_subset hpair (fun x _ hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [bergeEdgeCharge, Ne.symm hx.left, Ne.symm hx.right]), Finset.sum_pair hne]
      simp [bergeEdgeCharge, hlo, hhi]
    · have hsing : ({e.lo} : Finset (Fin n)) ⊆ matched := by simp [matched, hlo]
      rw [← Finset.sum_subset hsing (fun x hx hnx => by
        simp only [Finset.mem_singleton] at hnx
        have hxhi : e.hi ≠ x := fun h => by
          subst h
          simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hhi hx
        simp [bergeEdgeCharge, Ne.symm hnx, hxhi])]
      simp [bergeEdgeCharge, hlo, hhi]
    · have hsing : ({e.hi} : Finset (Fin n)) ⊆ matched := by simp [matched, hhi]
      rw [← Finset.sum_subset hsing (fun x hx hnx => by
        simp only [Finset.mem_singleton] at hnx
        have hxlo : e.lo ≠ x := fun h => by
          subst h
          simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact hlo hx
        simp [bergeEdgeCharge, hxlo, Ne.symm hnx])]
      simp [bergeEdgeCharge, hlo, hhi]
    · exact absurd h1 (by simp [hlo, hhi])
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  omega

private theorem bergeCharge_le_two {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n))
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi)
    {u : Fin n} (hum : (s.mate u).isSome) :
    bergeCharge s M_opt u ≤ 2 ∧
      (bergeCharge s M_opt u = 2 → ∃ e ∈ M_opt, ∃ f : Fin n, (s.mate f).isNone ∧
        ((e.lo = u ∧ e.hi = f) ∨ (e.hi = u ∧ e.lo = f))) := by
  let S := M_opt.filter fun e => e.lo = u ∨ e.hi = u
  have hch_eq : bergeCharge s M_opt u = ∑ e ∈ S, bergeEdgeCharge s e u := by
    simp only [bergeCharge, S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e.lo = u ∨ e.hi = u <;> simp [bergeEdgeCharge, h]
  have hcard_le : S.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
    by_contra hne
    simp only [S, Finset.mem_filter] at h1 h2
    have hd := hDisj e₁ h1.left e₂ h2.left hne
    rcases h1.right with h1l | h1r <;> rcases h2.right with h2l | h2r <;>
      [exact hd.left (h1l.trans h2l.symm); exact hd.right.left (h1l.trans h2r.symm);
       exact hd.right.right.left (h1r.trans h2l.symm);
       exact hd.right.right.right (h1r.trans h2r.symm)]
  rcases Finset.eq_empty_or_nonempty S with hSem | ⟨e₀, he₀⟩
  · rw [hch_eq, hSem, Finset.sum_empty]
    exact ⟨by omega, by omega⟩
  · have hSeq : S = {e₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨he₀,
        fun e he => Finset.card_le_one.mp hcard_le e he e₀ he₀⟩
    rw [hch_eq, hSeq, Finset.sum_singleton]
    simp only [S, Finset.mem_filter] at he₀
    refine ⟨by
        simp only [bergeEdgeCharge, he₀.right, ↓reduceIte]
        split_ifs <;> omega,
      fun h2 => ?_⟩
    simp only [bergeEdgeCharge, he₀.right, ↓reduceIte] at h2
    have hnot : ¬((s.mate e₀.lo).isSome ∧ (s.mate e₀.hi).isSome) := by
      intro hboth
      simp [hboth] at h2
    rcases he₀.right with hl | hr
    · have hhi_none : (s.mate e₀.hi).isNone := by
        cases h : s.mate e₀.hi with
        | none => rfl
        | some _ => exfalso; exact hnot ⟨hl ▸ hum, by simp [h]⟩
      exact ⟨e₀, he₀.left, e₀.hi, hhi_none, Or.inl ⟨hl, rfl⟩⟩
    · have hlo_none : (s.mate e₀.lo).isNone := by
        cases h : s.mate e₀.lo with
        | none => rfl
        | some _ => exfalso; exact hnot ⟨by simp [h], hr ▸ hum⟩
      exact ⟨e₀, he₀.left, e₀.lo, hlo_none, Or.inr ⟨hr, rfl⟩⟩

private theorem bergeCharge_pair_le_three {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet)
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi)
    {u v : Fin n} (huv : s.mate u = some v) :
    bergeCharge s M_opt u + bergeCharge s M_opt v ≤ 3 := by
  have hvu := s.mate_symm u v huv
  have hu := bergeCharge_le_two s M_opt hDisj (u := u) (by simp [huv])
  have hv := bergeCharge_le_two s M_opt hDisj (u := v) (by simp [hvu])
  by_contra hgt
  obtain ⟨e₁, he₁, fu, hfu, hinc1⟩ := hu.right (by omega)
  obtain ⟨e₂, he₂, fv, hfv, hinc2⟩ := hv.right (by omega)
  have hne_e : e₁ ≠ e₂ := fun heq => by
    subst heq
    rcases hinc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact s.mate_irrefl v (by rw [← h1, h3] at huv; exact huv)
    · rw [h2] at h3; rw [h3, hvu] at hfu; simp at hfu
    · rw [h2] at h3; rw [h3, hvu] at hfu; simp at hfu
    · exact s.mate_irrefl v (by rw [← h1, h3] at huv; exact huv)
  have hne_f : fu ≠ fv := by
    have hd := hDisj e₁ he₁ e₂ he₂ hne_e
    rcases hinc1 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hinc2 with ⟨_, h4⟩ | ⟨_, h4⟩ <;>
      [exact fun h => hd.right.right.right (h2.trans (h.trans h4.symm));
       exact fun h => hd.right.right.left (h2.trans (h.trans h4.symm));
       exact fun h => hd.right.left (h2.trans (h.trans h4.symm));
       exact fun h => hd.left (h2.trans (h.trans h4.symm))]
  have hmkEdge : ∀ (e : UndirectedEdge n) (a f : Fin n),
      e ∈ M_opt → ((e.lo = a ∧ e.hi = f) ∨ (e.hi = a ∧ e.lo = f)) →
      ∃ hlt : min f a < max f a, ⟨min f a, max f a, hlt⟩ ∈ s.edgeSet := by
    intro e a f he hinc
    have hlt : min f a < max f a := by
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h := e.lt <;> rw [h1, h2] at h
      · simp [min_eq_right h.le, max_eq_left h.le, h]
      · simp [min_eq_left h.le, max_eq_right h.le, h]
    refine ⟨hlt, ?_⟩
    have heq : (⟨min f a, max f a, hlt⟩ : UndirectedEdge n) = e := by
      rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h := e.lt <;> rw [h1, h2] at h <;>
        cases e <;> simp only [UndirectedEdge.mk.injEq] at * <;> subst h1 h2
      · exact ⟨min_eq_right h.le, max_eq_left h.le⟩
      · exact ⟨min_eq_left h.le, max_eq_right h.le⟩
    rw [heq]
    exact hSub he
  obtain ⟨hmin1, hm1⟩ := hmkEdge e₁ u fu he₁ hinc1
  obtain ⟨hmin2, hm2⟩ := hmkEdge e₂ v fv he₂ hinc2
  exact s.no_len3_aug u v huv fu fv hne_f hfu hfv hmin1 hm1 hmin2 hm2

private theorem DynamicMatchingState.fMate_invol {n : ℕ} (s : DynamicMatchingState n)
    {u : Fin n} (hu : u ∈ Finset.univ.filter fun u : Fin n => (s.mate u).isSome) :
    (s.mate u).getD u ∈ (Finset.univ.filter fun u : Fin n => (s.mate u).isSome) ∧
      (s.mate ((s.mate u).getD u)).getD ((s.mate u).getD u) = u := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  cases h : s.mate u with
  | none => simp [h] at hu
  | some v =>
    have hvu := s.mate_symm u v h
    exact ⟨by simp [hvu], by simp [hvu]⟩

private theorem DynamicMatchingState.card_matched_even {n : ℕ} (s : DynamicMatchingState n) :
    2 * ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) =
      (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  let fMate (u : Fin n) : Fin n := (s.mate u).getD u
  let loSet := matched.filter fun u => u < fMate u
  let hiSet := matched.filter fun u => fMate u < u
  have hdisj : Disjoint loSet hiSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : loSet ∪ hiSet = matched := by
    ext u
    simp only [loSet, hiSet, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      have hmu := hu
      simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
      cases h : s.mate u with
      | none => simp [h] at hmu
      | some v =>
        rcases lt_or_gt_of_ne (fun (heq : u = v) => s.mate_irrefl u (heq ▸ h)) with hlt | hgt
        · exact Or.inl ⟨hu, by simpa [fMate, h] using hlt⟩
        · exact Or.inr ⟨hu, by simpa [fMate, h] using hgt⟩
  have hcard_eq : loSet.card = hiSet.card := Finset.card_bij (fun u _ => fMate u)
    (fun u hu => by
      simp only [loSet, hiSet, Finset.mem_filter] at hu ⊢
      exact ⟨(s.fMate_invol hu.left).left, by
        rw [show fMate (fMate u) = u from (s.fMate_invol hu.left).right]
        exact hu.right⟩)
    (fun u hu v hv h => by
      simp only [loSet, Finset.mem_filter] at hu hv
      rw [← show fMate (fMate u) = u from (s.fMate_invol hu.left).right, h,
        show fMate (fMate v) = v from (s.fMate_invol hv.left).right])
    (fun v hv => by
      simp only [loSet, hiSet, Finset.mem_filter] at hv ⊢
      exact ⟨fMate v, ⟨(s.fMate_invol hv.left).left, by
          rw [show fMate (fMate v) = v from (s.fMate_invol hv.left).right]
          exact hv.right⟩,
        (s.fMate_invol hv.left).right⟩)
  have htot : matched.card = 2 * loSet.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    omega
  change 2 * (matched.card / 2) = matched.card
  omega

/-- **Berge Length-5 Augmenting-Path Theorem (`(3/2)`-Approximation):**
Any matching `M` satisfying `no_len1_aug` and `no_len3_aug` satisfies
`2 * M_opt.card ≤ 3 * matchCard s` against every valid matching `M_opt ⊆ s.edgeSet`
(cf. [Berge1957]). -/
theorem two_mul_opt_le_three_mul_card_of_no_len3_aug {n : ℕ} (s : DynamicMatchingState n)
    (M_opt : Finset (UndirectedEdge n)) (hSub : M_opt ⊆ s.edgeSet)
    (hDisj : ∀ e₁ ∈ M_opt, ∀ e₂ ∈ M_opt, e₁ ≠ e₂ →
      e₁.lo ≠ e₂.lo ∧ e₁.lo ≠ e₂.hi ∧ e₁.hi ≠ e₂.lo ∧ e₁.hi ≠ e₂.hi) :
    2 * M_opt.card ≤
      3 * ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) := by
  let matched : Finset (Fin n) := Finset.univ.filter fun u : Fin n => (s.mate u).isSome
  let fMate (u : Fin n) : Fin n := (s.mate u).getD u
  have hsum_ch : ∑ u ∈ matched, bergeCharge s M_opt u = 2 * M_opt.card :=
    bergeCharge_sum_matched s M_opt hSub
  have hsum_mate : ∑ u ∈ matched, bergeCharge s M_opt (fMate u) =
      ∑ u ∈ matched, bergeCharge s M_opt u :=
    Finset.sum_nbij fMate (fun u hu => (s.fMate_invol hu).left)
      (fun u hu v hv h => by
        rw [← show fMate (fMate u) = u from (s.fMate_invol hu).right, h,
          show fMate (fMate v) = v from (s.fMate_invol hv).right])
      (fun u hu => ⟨fMate u, (s.fMate_invol hu).left, (s.fMate_invol hu).right⟩) (fun _ _ => rfl)
  have hbound : 2 * (∑ u ∈ matched, bergeCharge s M_opt u) ≤ 3 * matched.card := by
    calc 2 * (∑ u ∈ matched, bergeCharge s M_opt u)
        = (∑ u ∈ matched, bergeCharge s M_opt u) +
          (∑ u ∈ matched, bergeCharge s M_opt (fMate u)) := by rw [hsum_mate]; omega
      _ = ∑ u ∈ matched, (bergeCharge s M_opt u + bergeCharge s M_opt (fMate u)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _u ∈ matched, 3 := Finset.sum_le_sum fun u hu => by
          simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          cases h : s.mate u with
          | none => simp [h] at hu
          | some v => simpa [fMate, h] using bergeCharge_pair_le_three s M_opt hSub hDisj h
      _ = 3 * matched.card := by rw [Finset.sum_const, smul_eq_mul]; omega
  have heven : 2 * (matched.card / 2) = matched.card := s.card_matched_even
  change 2 * M_opt.card ≤ 3 * (matched.card / 2)
  omega

/-- Handle-addressed dynamic simple graph state extending `DynamicMatchingState n` with `mCap`
edge handles for `O(1)` WordRAM edge lookup. -/
structure DynamicMatchingHandleState (n mCap : ℕ) extends DynamicMatchingState n where
  /-- Edge-handle table mapping each handle ID to its active edge, if any. -/
  handles : Fin mCap → Option (UndirectedEdge n)
  handles_inj : ∀ e₁ e₂ e, handles e₁ = some e → handles e₂ = some e → e₁ = e₂
  mem_edgeSet_iff : ∀ e, e ∈ edgeSet ↔ ∃ eid, handles eid = some e

/-- Empty `n`-vertex handle-addressed dynamic matching state with capacity `mCap`. -/
@[expose] def DynamicMatchingHandleState.empty (n mCap : ℕ) : DynamicMatchingHandleState n mCap :=
  { DynamicMatchingState.empty n with
    handles := fun _ => none
    handles_inj := fun _ _ _ h => nomatch h
    mem_edgeSet_iff := fun _ => by simp [DynamicMatchingState.empty] }

/-- Operations of handle-addressed fully dynamic `(3/2)`-approximate matching. -/
inductive DynamicMatchingOp (n mCap : ℕ) where
  | insertEdge (eid : Fin mCap) (e : UndirectedEdge n)
  | deleteEdge (eid : Fin mCap)
  | matchedMate (u : Fin n)
  | matchingSize
  deriving DecidableEq, Repr

/-- Result types of `DynamicMatchingOp`. -/
abbrev DynamicMatchingOp.Result {n mCap : ℕ} : DynamicMatchingOp n mCap → Type
  | .insertEdge _ _ => PUnit
  | .deleteEdge _ => PUnit
  | .matchedMate _ => Option (Fin n)
  | .matchingSize => ℕ

/-- Admissibility precondition for `DynamicMatchingOp`. -/
@[expose] def dynamicMatchingValid {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    DynamicMatchingOp n mCap → Prop
  | .insertEdge eid e => s.handles eid = none ∧ e ∉ s.edgeSet
  | .deleteEdge eid => (s.handles eid).isSome
  | .matchedMate _ => True
  | .matchingSize => True

/-- Relational transition predicate for `DynamicMatchingOp` (allowing deterministic surrogate-swap
tie-breaking while requiring every output state to satisfy `no_len1_aug` and `no_len3_aug`). -/
@[expose] def dynamicMatchingStep {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    (o : DynamicMatchingOp n mCap) → DynamicMatchingHandleState n mCap → o.Result → Prop
  | .insertEdge eid e, s', r =>
      s'.handles = Function.update s.handles eid (some e) ∧ r = PUnit.unit
  | .deleteEdge eid, s', r => s'.handles = Function.update s.handles eid none ∧ r = PUnit.unit
  | .matchedMate u, s', r => s' = s ∧ r = s.mate u
  | .matchingSize, s', r =>
      s' = s ∧ r = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2

/-- Canonical relational `StateTransitionSpec` for fully dynamic `(3/2)`-approximate matching. -/
@[expose] def dynamicMatchingSpec (n mCap : ℕ) : StateTransitionSpec where
  State := DynamicMatchingHandleState n mCap
  Op := DynamicMatchingOp n mCap
  Result := DynamicMatchingOp.Result
  valid := dynamicMatchingValid
  step := dynamicMatchingStep

/-! ### Neiman-Solomon WordRAM Register Map, Arena Space, Charges, and Machine Code -/

/-- Register count (`40`) of the Neiman-Solomon dynamic matching WordRAM machine. -/
abbrev rNS : ℕ := 40
private abbrev nsN : Fin rNS := ⟨0, by decide⟩
private abbrev nsMCap : Fin rNS := ⟨1, by decide⟩
private abbrev nsBase : Fin rNS := ⟨2, by decide⟩
private abbrev nsFrontier : Fin rNS := ⟨3, by decide⟩
private abbrev nsZeroP : Fin rNS := ⟨4, by decide⟩
private abbrev nsOneP : Fin rNS := ⟨5, by decide⟩
private abbrev nsTwoP : Fin rNS := ⟨6, by decide⟩
private abbrev nsMateBase : Fin rNS := ⟨7, by decide⟩
private abbrev nsDegBase : Fin rNS := ⟨8, by decide⟩
private abbrev nsAdjHeadBase : Fin rNS := ⟨9, by decide⟩
private abbrev nsFreeHeadBase : Fin rNS := ⟨10, by decide⟩
private abbrev nsVFreeBase : Fin rNS := ⟨11, by decide⟩
private abbrev nsActBase : Fin rNS := ⟨12, by decide⟩
private abbrev nsPosBase : Fin rNS := ⟨13, by decide⟩
private abbrev nsHeToBase : Fin rNS := ⟨14, by decide⟩
private abbrev nsAdjPrevBase : Fin rNS := ⟨15, by decide⟩
private abbrev nsAdjNextBase : Fin rNS := ⟨16, by decide⟩
private abbrev nsFreePrevBase : Fin rNS := ⟨17, by decide⟩
private abbrev nsFreeNextBase : Fin rNS := ⟨18, by decide⟩
private abbrev nsMCur : Fin rNS := ⟨19, by decide⟩
private abbrev nsMEpoch : Fin rNS := ⟨20, by decide⟩
private abbrev nsDelta : Fin rNS := ⟨21, by decide⟩
private abbrev nsMatchCnt : Fin rNS := ⟨22, by decide⟩
private abbrev nsTag1 : Fin rNS := ⟨23, by decide⟩
private abbrev nsTag0 : Fin rNS := ⟨24, by decide⟩
private abbrev nsArg0 : Fin rNS := ⟨25, by decide⟩
private abbrev nsArg1 : Fin rNS := ⟨26, by decide⟩
private abbrev nsArg2 : Fin rNS := ⟨27, by decide⟩
private abbrev nsOut : Fin rNS := ⟨28, by decide⟩
private abbrev nsCur : Fin rNS := ⟨29, by decide⟩
private abbrev nsZ : Fin rNS := ⟨30, by decide⟩
private abbrev nsO : Fin rNS := ⟨31, by decide⟩
private abbrev nsT0 : Fin rNS := ⟨32, by decide⟩
private abbrev nsT1 : Fin rNS := ⟨33, by decide⟩
private abbrev nsT2 : Fin rNS := ⟨34, by decide⟩
private abbrev nsT3 : Fin rNS := ⟨35, by decide⟩
private abbrev nsT4 : Fin rNS := ⟨36, by decide⟩
private abbrev nsT5 : Fin rNS := ⟨37, by decide⟩
private abbrev nsT6 : Fin rNS := ⟨38, by decide⟩
private abbrev nsT7 : Fin rNS := ⟨39, by decide⟩
private theorem nsSet_regs_of_gt {x : Data rNS} {r i : Fin rNS} {v : ℕ}
    (hr : 28 ≤ r.val) (hi : i.val ≤ 27) : (x.set r v).regs i = x.regs i :=
  Data.set_regs_of_ne (fun h => by subst h; omega) _
private def nsInputReg (i : Fin rNS) : Bool := decide (23 ≤ i.val)

/-- Arena space (`5 * n + 12 * mCap` words) for
`NeimanSolomon` on `WordRAM`: `5 * n` vertex words (`mate`, `deg`, `adjHead`, `freeHead`,
`vFree`), `2 * mCap` active-edge words (`activeEdges`, `edgePos`), and `10 * mCap` half-edge
words (`heTo`, `adjPrev`, `adjNext`, `freePrev`, `freeNext`). -/
@[expose, wram_arith] def neimanSolomonSpace (n mCap : ℕ) : ℕ := 5 * n + 12 * mCap
private def nsPotConst : ℕ := 1600
private def neimanSolomonPotential (x : Data rNS) : ℕ :=
  nsPotConst * (if x.regs nsMEpoch ≤ x.regs nsMCur then x.regs nsMCur - x.regs nsMEpoch
    else x.regs nsMEpoch - x.regs nsMCur)

/-- Per-operation dynamic-edge-count amortized WordRAM instruction charge `O(√(|E| + 1))` for
`insertEdge` / `deleteEdge` (strictly independent of `n`) and `O(1)` worst-case for queries. -/
@[expose] def neimanSolomonCharge {n mCap : ℕ} (s : DynamicMatchingHandleState n mCap) :
    DynamicMatchingOp n mCap → ℕ
  | .insertEdge _ _ => 800 * (Nat.sqrt (2 * s.edgeSet.card + 2) + 4) + 2400
  | .deleteEdge _ => 800 * (Nat.sqrt (2 * s.edgeSet.card + 2) + 4) + 2400
  | .matchedMate _ => 10
  | .matchingSize => 8
private def nsAllocSpan : Code .exact rNS := ram_exact[
    nsBase ← nsFrontier; nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN;
    nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN; nsFrontier ← nsFrontier + nsN;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap;
    nsFrontier ← nsFrontier + nsMCap; nsFrontier ← nsFrontier + nsMCap ]
private def nsInitSetup : Code .exact rNS := ram_exact[ nsZeroP ← #0; nsOneP ← #1; nsTwoP ← #2;
    nsMCur ← #0; nsMEpoch ← #0; nsDelta ← #1; nsMatchCnt ← #0; nsMateBase ← nsBase;
    nsDegBase ← nsMateBase + nsN; nsAdjHeadBase ← nsDegBase + nsN;
    nsFreeHeadBase ← nsAdjHeadBase + nsN; nsVFreeBase ← nsFreeHeadBase + nsN;
    nsActBase ← nsVFreeBase + nsN; nsPosBase ← nsActBase + nsMCap;
    nsHeToBase ← nsPosBase + nsMCap; nsT0 ← nsMCap + nsMCap; nsAdjPrevBase ← nsHeToBase + nsT0;
    nsAdjNextBase ← nsAdjPrevBase + nsT0; nsFreePrevBase ← nsAdjNextBase + nsT0;
    nsFreeNextBase ← nsFreePrevBase + nsT0 ]
private def nsDllPushCode (isFree : Bool) : Code .exact rNS :=
  let headB := if isFree then nsFreeHeadBase else nsAdjHeadBase
  let prevB := if isFree then nsFreePrevBase else nsAdjPrevBase
  let nextB := if isFree then nsFreeNextBase else nsAdjNextBase
  ram_exact[
    nsT6 ← headB + nsT3; nsT7 ← *nsT6; nsT6 ← nextB + nsT4; *nsT6 ← nsT7;
    nsT6 ← prevB + nsT4; *nsT6 ← nsZeroP;
    if nsZeroP < nsT7 then [
      nsT7 ← nsT7 - nsOneP; nsT6 ← prevB + nsT7; nsT7 ← nsT4 + nsOneP; *nsT6 ← nsT7
    ] else [ nsT6 ← nsZeroP ];
    nsT6 ← headB + nsT3; nsT7 ← nsT4 + nsOneP; *nsT6 ← nsT7 ]
private def nsDllPopCode (isFree : Bool) : Code .exact rNS :=
  let headB := if isFree then nsFreeHeadBase else nsAdjHeadBase
  let prevB := if isFree then nsFreePrevBase else nsAdjPrevBase
  let nextB := if isFree then nsFreeNextBase else nsAdjNextBase
  ram_exact[
    nsT6 ← prevB + nsT4; nsT5 ← *nsT6; nsT6 ← nextB + nsT4; nsT7 ← *nsT6;
    if nsZeroP < nsT5 then [ nsT6 ← nsT5 - nsOneP; nsT6 ← nextB + nsT6; *nsT6 ← nsT7 ]
    else [ nsT6 ← headB + nsT3; *nsT6 ← nsT7 ];
    if nsZeroP < nsT7 then [ nsT6 ← nsT7 - nsOneP; nsT6 ← prevB + nsT6; *nsT6 ← nsT5 ]
    else [ nsT6 ← nsZeroP ] ]
private def nsTwinCode (rH rOut : Fin rNS) : Code .exact rNS := ram_exact[ nsT7 ← rH % nsTwoP;
    if nsT7 = nsZeroP then [ rOut ← rH + nsOneP ] else [ rOut ← rH - nsOneP ] ]
private def nsMarkFreeBody : Code .exact rNS := ram_exact[ nsT2 ← nsT2 - nsOneP;
    nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6; ⟪nsTwinCode nsT2 nsT4⟫; ⟪nsDllPushCode true⟫;
    nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ]
private def nsMarkFreeCode (rU : Fin rNS) : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + rU;
    *nsT6 ← nsZeroP; nsT6 ← nsAdjHeadBase + rU; nsT2 ← *nsT6;
    while nsZeroP < nsT2 do [ ⟪nsMarkFreeBody⟫ ] ]
private def nsMarkNotFreeBody : Code .exact rNS := ram_exact[ nsT2 ← nsT2 - nsOneP;
    nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6; ⟪nsTwinCode nsT2 nsT4⟫; ⟪nsDllPopCode true⟫;
    nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ]
private def nsMarkNotFreeCode (rU : Fin rNS) : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase +
    rU; *nsT6 ← nsOneP; nsT6 ← nsAdjHeadBase + rU; nsT2 ← *nsT6;
    while nsZeroP < nsT2 do [ ⟪nsMarkNotFreeBody⟫ ] ]
private def nsMatchPairCode (rA rB : Fin rNS) : Code .exact rNS := ram_exact[ nsT6 ← nsMateBase +
    rA; nsT7 ← rB + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + rB; nsT7 ← rA + nsOneP;
    *nsT6 ← nsT7; nsMatchCnt ← nsMatchCnt + nsOneP ]
private def nsSettleLowBody : Code .exact rNS := ram_exact[ nsT5 ← nsT1 - nsOneP;
    nsT6 ← nsHeToBase + nsT5; nsT2 ← *nsT6; nsT6 ← nsMateBase + nsT2; nsT3 ← *nsT6;
    if nsT3 = nsZeroP then [ ⟪nsMatchPairCode nsT0 nsT2⟫;
    nsT1 ← nsZeroP ] else [ nsT3 ← nsT3 - nsOneP; nsT6 ← nsFreeHeadBase + nsT3; nsT4 ← *nsT6;
    if nsZeroP < nsT4 then [ nsT4 ← nsT4 - nsOneP; nsT6 ← nsHeToBase + nsT4; nsT1 ← *nsT6;
    nsT6 ← nsMateBase + nsT0; nsT7 ← nsT2 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT2;
    nsT7 ← nsT0 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT3; nsT7 ← nsT1 + nsOneP;
    *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT1; nsT7 ← nsT3 + nsOneP; *nsT6 ← nsT7;
    nsMatchCnt ← nsMatchCnt + nsOneP; ⟪nsMarkNotFreeCode nsT1⟫;
    nsT1 ← nsZeroP ] else [ nsT6 ← nsAdjNextBase + nsT5; nsT1 ← *nsT6 ] ] ]
private def nsSettleLowCode : Code .exact rNS := ram_exact[ nsT6 ← nsFreeHeadBase + nsT0;
    nsT1 ← *nsT6; if nsZeroP < nsT1 then [ nsT1 ← nsT1 - nsOneP; nsT6 ← nsHeToBase + nsT1;
    nsT1 ← *nsT6; ⟪nsMarkNotFreeCode nsT1⟫;
    ⟪nsMatchPairCode nsT0 nsT1⟫ ] else [ nsT6 ← nsAdjHeadBase + nsT0; nsT1 ← *nsT6;
    while nsZeroP < nsT1 do [ ⟪nsSettleLowBody⟫ ]; nsT6 ← nsMateBase + nsT0; nsT1 ← *nsT6;
    if nsT1 = nsZeroP then [ ⟪nsMarkFreeCode nsT0⟫ ] else [ nsT6 ← nsZeroP ] ] ]
private def nsSurrogateBody : Code .exact rNS := ram_exact[ nsT5 ← nsT1 - nsOneP;
    nsT6 ← nsHeToBase + nsT5; nsT2 ← *nsT6; nsT6 ← nsMateBase + nsT2; nsT3 ← *nsT6;
    nsT3 ← nsT3 - nsOneP; nsT6 ← nsDegBase + nsT3; nsT4 ← *nsT6;
    if nsT4 < nsDelta then [ nsT6 ← nsMateBase + nsT0; nsT7 ← nsT2 + nsOneP; *nsT6 ← nsT7;
    nsT6 ← nsMateBase + nsT2; nsT7 ← nsT0 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsMateBase + nsT3;
    *nsT6 ← nsZeroP; nsT0 ← nsT3; nsT1 ← nsZeroP ] else [ nsT6 ← nsAdjNextBase + nsT5;
    nsT1 ← *nsT6 ] ]
private def nsSettleCode : Code .exact rNS := ram_exact[ nsT6 ← nsFreeHeadBase + nsT0;
    nsT1 ← *nsT6; if nsZeroP < nsT1 then [ ⟪nsSettleLowCode⟫ ] else [ nsT6 ← nsDegBase + nsT0;
    nsT2 ← *nsT6; nsT3 ← nsDelta + nsDelta; if nsT3 < nsT2 then [ nsT6 ← nsAdjHeadBase + nsT0;
    nsT1 ← *nsT6; while nsZeroP < nsT1 do [ ⟪nsSurrogateBody⟫ ];
    ⟪nsSettleLowCode⟫ ] else [ ⟪nsSettleLowCode⟫ ] ] ]
private def nsRecomputeDeltaCode : Code .exact rNS := ram_exact[ nsMEpoch ← nsMCur;
    nsT0 ← nsMCur + nsMCur; nsT0 ← nsT0 + nsOneP; nsT1 ← nsZeroP; nsT2 ← nsOneP;
    while nsT2 < nsT0 do [ nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1;
    nsT2 ← nsT2 + nsOneP ]; nsDelta ← nsT1 + nsOneP ]
private def nsUpdateEpochGrowCode : Code .exact rNS := ram_exact[ nsT0 ← nsMEpoch + nsMEpoch;
    if nsT0 < nsMCur then [ ⟪nsRecomputeDeltaCode⟫ ] else [ nsT6 ← nsZeroP ] ]
private def nsCheckFreeVertCode : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + nsT0;
    nsT1 ← *nsT6; if nsT1 = nsZeroP then [ nsT6 ← nsDegBase + nsT0; nsT1 ← *nsT6;
    nsT2 ← nsDelta + nsDelta; if nsT2 < nsT1 then [ ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] else [ nsT6 ← nsZeroP ] ]
private def nsShrinkRebuildBody : Code .exact rNS := ram_exact[ nsT6 ← nsActBase + nsArg1;
    nsT1 ← *nsT6; nsT1 ← nsT1 + nsT1; nsT6 ← nsHeToBase + nsT1; nsT0 ← *nsT6;
    nsT1 ← nsT1 + nsOneP; nsT6 ← nsHeToBase + nsT1; nsArg2 ← *nsT6; ⟪nsCheckFreeVertCode⟫;
    nsT0 ← nsArg2; ⟪nsCheckFreeVertCode⟫; nsArg1 ← nsArg1 + nsOneP ]
private def nsShrinkRebuildCode : Code .exact rNS := ram_exact[ nsT0 ← nsMCur + nsMCur;
    if nsT0 < nsMEpoch then [ ⟪nsRecomputeDeltaCode⟫; nsArg1 ← nsZeroP;
    while nsArg1 < nsMCur do [ ⟪nsShrinkRebuildBody⟫ ] ] else [ nsT6 ← nsZeroP ] ]
private def nsPushFreeLoCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg1; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPushCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]
private def nsPushFreeHiCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg2; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg1; nsT4 ← nsT0; ⟪nsDllPushCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]
private def nsInsertPostCode : Code .exact rNS := ram_exact[ nsT6 ← nsVFreeBase + nsArg1;
    nsT2 ← *nsT6; nsT6 ← nsVFreeBase + nsArg2; nsT3 ← *nsT6;
    if nsT2 = nsZeroP then [ if nsT3 = nsZeroP then [ nsT0 ← nsArg1; ⟪nsMarkNotFreeCode nsT0⟫;
    nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsMatchPairCode nsArg1 nsArg2⟫ ] else [ nsT0 ← nsArg1; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] ] else [ if nsT3 = nsZeroP then [ nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] ]
private def nsInsertPreCode : Code .exact rNS := ram_exact[ nsT0 ← nsArg0 + nsArg0;
    nsT1 ← nsT0 + nsOneP; nsT6 ← nsHeToBase + nsT0; *nsT6 ← nsArg2; nsT6 ← nsHeToBase + nsT1;
    *nsT6 ← nsArg1; nsT6 ← nsActBase + nsMCur; *nsT6 ← nsArg0; nsT6 ← nsPosBase + nsArg0;
    *nsT6 ← nsMCur; nsMCur ← nsMCur + nsOneP; nsT6 ← nsDegBase + nsArg1; nsT7 ← *nsT6;
    nsT7 ← nsT7 + nsOneP; *nsT6 ← nsT7; nsT6 ← nsDegBase + nsArg2; nsT7 ← *nsT6;
    nsT7 ← nsT7 + nsOneP; *nsT6 ← nsT7; nsT3 ← nsArg1; nsT4 ← nsT0 ]
private def nsInsertEdgeCode : Code .exact rNS := ram_exact[ ⟪nsInsertPreCode⟫;
    ⟪nsDllPushCode false⟫; nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPushCode false⟫; ⟪nsPushFreeLoCode⟫;
    ⟪nsPushFreeHiCode⟫; ⟪nsUpdateEpochGrowCode⟫; ⟪nsInsertPostCode⟫ ]
private def nsPopFreeLoCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg1; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPopCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]
private def nsPopFreeHiCode : Code .exact rNS :=
  ram_exact[ nsT6 ← nsVFreeBase + nsArg2; nsT2 ← *nsT6;
    if nsT2 = nsZeroP then [ nsT3 ← nsArg1; nsT4 ← nsT0; ⟪nsDllPopCode true⟫ ]
    else [ nsT6 ← nsZeroP ] ]
private def nsDeleteUnmatchCode : Code .exact rNS := ram_exact[ nsT6 ← nsMateBase + nsArg1;
    nsT2 ← *nsT6; nsT3 ← nsArg2 + nsOneP; if nsT2 = nsT3 then [ nsT6 ← nsMateBase + nsArg1;
    *nsT6 ← nsZeroP; nsT6 ← nsMateBase + nsArg2; *nsT6 ← nsZeroP;
    nsMatchCnt ← nsMatchCnt - nsOneP; nsT0 ← nsArg1; ⟪nsSettleCode⟫; nsT6 ← nsMateBase + nsArg2;
    nsT2 ← *nsT6; if nsT2 = nsZeroP then [ nsT0 ← nsArg2;
    ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ] else [ nsT6 ← nsZeroP ] ]
private def nsDeletePostCode : Code .exact rNS :=
  ram_exact[ ⟪nsDeleteUnmatchCode⟫; ⟪nsShrinkRebuildCode⟫ ]
private def nsDeletePreCode : Code .exact rNS := ram_exact[ nsT0 ← nsArg0 + nsArg0;
    nsT1 ← nsT0 + nsOneP; nsT6 ← nsHeToBase + nsT0; nsArg2 ← *nsT6; nsT6 ← nsHeToBase + nsT1;
    nsArg1 ← *nsT6; nsT6 ← nsPosBase + nsArg0; nsT2 ← *nsT6; nsMCur ← nsMCur - nsOneP;
    nsT6 ← nsActBase + nsMCur; nsT3 ← *nsT6; nsT6 ← nsActBase + nsT2; *nsT6 ← nsT3;
    nsT6 ← nsPosBase + nsT3; *nsT6 ← nsT2; nsT6 ← nsDegBase + nsArg1; nsT7 ← *nsT6;
    nsT7 ← nsT7 - nsOneP; *nsT6 ← nsT7; nsT6 ← nsDegBase + nsArg2; nsT7 ← *nsT6;
    nsT7 ← nsT7 - nsOneP; *nsT6 ← nsT7; nsT3 ← nsArg1; nsT4 ← nsT0 ]
private def nsDeleteEdgeCode : Code .exact rNS := ram_exact[ ⟪nsDeletePreCode⟫;
    ⟪nsDllPopCode false⟫; nsT3 ← nsArg2; nsT4 ← nsT1; ⟪nsDllPopCode false⟫; ⟪nsPopFreeLoCode⟫;
    ⟪nsPopFreeHiCode⟫; ⟪nsDeletePostCode⟫ ]
private def nsMatchedMateCode : Code .exact rNS :=
  ram_exact[ nsT0 ← nsMateBase + nsArg0; nsOut ← *nsT0 ]
private def nsMatchingSizeCode : Code .exact rNS := ram_exact[ nsOut ← nsMatchCnt ]

/-- Unified 2-bit-tag dispatcher for `DynamicMatchingOp`:
`(0,0)` = `matchingSize`, `(0,1)` = `matchedMate`, `(1,0)` = `insertEdge`,
`(1,1)` = `deleteEdge`. -/
private def nsDispatchCode : Code .exact rNS := ram_exact[ if nsTag1 = nsZeroP then [ if nsTag0 =
    nsZeroP then [ ⟪nsMatchingSizeCode⟫ ] else [ ⟪nsMatchedMateCode⟫ ] ] else [ if nsTag0 =
    nsZeroP then [ ⟪nsInsertEdgeCode⟫ ] else [ ⟪nsDeleteEdgeCode⟫ ] ] ]

/-- Uniform `SubroutineCode .exact rNS 2` bundle for Neiman-Solomon fully dynamic
`(3/2)`-approximate matching. -/
def neimanSolomonSubroutine : SubroutineCode .exact rNS 2 where
  allocSpan := nsAllocSpan
  initSetup := nsInitSetup
  code := nsDispatchCode
  frontierReg := nsFrontier
  baseReg := nsBase
  initParams := ![nsN, nsMCap]
  curReg := nsCur
  zeroReg := nsZ
  oneReg := nsO
  incCur := .exactBin .add nsCur nsCur nsO
  input := nsInputReg
  output := nsOut

/-- Frontier register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_frontierReg :
    neimanSolomonSubroutine.frontierReg = ⟨3, by decide⟩ := by rfl

/-- Initialization parameter registers `![n, mCap]` of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_initParams :
    neimanSolomonSubroutine.initParams = ![⟨0, by decide⟩, ⟨1, by decide⟩] := by rfl

/-- Persistent base-address register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_baseReg :
    neimanSolomonSubroutine.baseReg = ⟨2, by decide⟩ := by rfl

/-- Input/scratch register mask of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_input (i : Fin rNS) :
    neimanSolomonSubroutine.input i = decide (23 ≤ i.val) := by rfl

/-- Primary output register of `neimanSolomonSubroutine`. -/
@[simp] theorem neimanSolomonSubroutine_output :
    neimanSolomonSubroutine.output = ⟨28, by decide⟩ := by rfl

/-! ### Neiman-Solomon Concrete State, Doubly-Linked Lists, Invariant, and Core Primitives -/
private def nsMateOf {n : ℕ} (base : ℕ) (x : Data rNS) (v : Fin n) : ℕ := x.mem (base + v.val)
private def nsDegOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ := x.mem (base + n + v.val)
private def nsAdjHeadOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ := x.mem (base + 2 * n + v.val)
private def nsFreeHeadOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ := x.mem (base + 3 * n + v.val)
private def nsVFreeOf (n base : ℕ) (x : Data rNS) (v : Fin n) : ℕ := x.mem (base + 4 * n + v.val)
private def nsActOf (n base : ℕ) (x : Data rNS) (i : ℕ) : ℕ := x.mem (base + 5 * n + i)
private def nsPosOf (n mCap base : ℕ) (x : Data rNS) (eid : Fin mCap) : ℕ :=
  x.mem (base + 5 * n + mCap + eid.val)
private def nsHeToOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 2 * mCap + h.val)
private def nsAdjPrevOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 4 * mCap + h.val)
private def nsAdjNextOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 6 * mCap + h.val)
private def nsFreePrevOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 8 * mCap + h.val)
private def nsFreeNextOf (n mCap base : ℕ) (x : Data rNS) (h : Fin (2 * mCap)) : ℕ :=
  x.mem (base + 5 * n + 10 * mCap + h.val)
private def nsTwinFin {mCap : ℕ} (h : Fin (2 * mCap)) : Fin (2 * mCap) :=
  if h0 : h.val % 2 = 0 then ⟨h.val + 1, by omega⟩ else ⟨h.val - 1, by omega⟩
private theorem nsTwinFin_invol {mCap : ℕ} (h : Fin (2 * mCap)) : nsTwinFin (nsTwinFin h) = h := by
  ext
  by_cases h1 : h.val % 2 = 0
  · have h2 : (h.val + 1) % 2 ≠ 0 := by omega
    simp [nsTwinFin, h1, h2]
  · have h2 : (h.val - 1) % 2 = 0 := by omega
    simp [nsTwinFin, h1, h2]
    omega
private theorem nsTwinFin_val {mCap : ℕ} (h : Fin (2 * mCap)) :
    (nsTwinFin h).val = if h.val % 2 = 0 then h.val + 1 else h.val - 1 := by
  simp only [nsTwinFin]
  split_ifs <;> rfl

/-- Persistent base-register invariant for `NeimanSolomon` registers `0..18`. -/
private structure NSBaseRegs (n mCap base : ℕ) (x : Data rNS) : Prop where
  regs_n : x.regs nsN = n
  regs_mCap : x.regs nsMCap = mCap
  regs_base : x.regs nsBase = base
  regs_frontier : x.regs nsFrontier = base + neimanSolomonSpace n mCap
  regs_zeroP : x.regs nsZeroP = 0
  regs_oneP : x.regs nsOneP = 1
  regs_twoP : x.regs nsTwoP = 2
  regs_mateBase : x.regs nsMateBase = base
  regs_degBase : x.regs nsDegBase = base + n
  regs_adjHeadBase : x.regs nsAdjHeadBase = base + 2 * n
  regs_freeHeadBase : x.regs nsFreeHeadBase = base + 3 * n
  regs_vFreeBase : x.regs nsVFreeBase = base + 4 * n
  regs_actBase : x.regs nsActBase = base + 5 * n
  regs_posBase : x.regs nsPosBase = base + 5 * n + mCap
  regs_heToBase : x.regs nsHeToBase = base + 5 * n + 2 * mCap
  regs_adjPrevBase : x.regs nsAdjPrevBase = base + 5 * n + 4 * mCap
  regs_adjNextBase : x.regs nsAdjNextBase = base + 5 * n + 6 * mCap
  regs_freePrevBase : x.regs nsFreePrevBase = base + 5 * n + 8 * mCap
  regs_freeNextBase : x.regs nsFreeNextBase = base + 5 * n + 10 * mCap
private theorem nsBaseRegs_of_eq {n mCap base : ℕ} {x y : Data rNS} (h : NSBaseRegs n mCap base x)
    (hreg : ∀ i : Fin rNS, i.val ≤ 18 → y.regs i = x.regs i) : NSBaseRegs n mCap base y where
  regs_n := (hreg nsN (by decide)).trans h.regs_n
  regs_mCap := (hreg nsMCap (by decide)).trans h.regs_mCap
  regs_base := (hreg nsBase (by decide)).trans h.regs_base
  regs_frontier := (hreg nsFrontier (by decide)).trans h.regs_frontier
  regs_zeroP := (hreg nsZeroP (by decide)).trans h.regs_zeroP
  regs_oneP := (hreg nsOneP (by decide)).trans h.regs_oneP
  regs_twoP := (hreg nsTwoP (by decide)).trans h.regs_twoP
  regs_mateBase := (hreg nsMateBase (by decide)).trans h.regs_mateBase
  regs_degBase := (hreg nsDegBase (by decide)).trans h.regs_degBase
  regs_adjHeadBase := (hreg nsAdjHeadBase (by decide)).trans h.regs_adjHeadBase
  regs_freeHeadBase := (hreg nsFreeHeadBase (by decide)).trans h.regs_freeHeadBase
  regs_vFreeBase := (hreg nsVFreeBase (by decide)).trans h.regs_vFreeBase
  regs_actBase := (hreg nsActBase (by decide)).trans h.regs_actBase
  regs_posBase := (hreg nsPosBase (by decide)).trans h.regs_posBase
  regs_heToBase := (hreg nsHeToBase (by decide)).trans h.regs_heToBase
  regs_adjPrevBase := (hreg nsAdjPrevBase (by decide)).trans h.regs_adjPrevBase
  regs_adjNextBase := (hreg nsAdjNextBase (by decide)).trans h.regs_adjNextBase
  regs_freePrevBase := (hreg nsFreePrevBase (by decide)).trans h.regs_freePrevBase
  regs_freeNextBase := (hreg nsFreeNextBase (by decide)).trans h.regs_freeNextBase
private theorem IndList.mem_of_next_eq {cap : ℕ} {next : Fin cap → ℕ} {hd : ℕ}
    {l : List (Fin cap)} (hl : IndList next hd l) {x y : Fin cap}
    (hx : x ∈ l) (hn : next x = y.val + 1) : y ∈ l := by
  induction hl with
  | nil => cases hx
  | @cons a rest ha hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · rw [hn] at hrest
      generalize hv : y.val + 1 = v at hrest
      cases hrest with
      | nil => omega
      | @cons b _ _ _ =>
        have hb : b = y := Fin.ext (by omega)
        subst hb
        simp
    · exact List.mem_cons_of_mem a (ih hxr)
private theorem IndList.next_ne_self {cap : ℕ} {next : Fin cap → ℕ} {hd : ℕ}
    {l : List (Fin cap)} (hl : IndList next hd l) {x : Fin cap} (hx : x ∈ l) :
    next x ≠ x.val + 1 := by
  induction hl with
  | nil => cases hx
  | @cons a rest ha hrest ih =>
    rcases List.mem_cons.mp hx with rfl | hxr
    · intro hn
      rw [hn] at hrest
      generalize hv : x.val + 1 = v at hrest
      cases hrest with
      | nil => omega
      | @cons b _ _ _ =>
        have hb : b = x := Fin.ext (by omega)
        subst hb
        exact ha (List.mem_cons_self ..)
    · exact ih hxr
private theorem IndList.erase_node {cap : ℕ} {next next' : Fin cap → ℕ} {hd : ℕ}
    {l : List (Fin cap)} {h₀ : Fin cap} (hl : IndList next hd l) (hmem : h₀ ∈ l)
    (hnext : ∀ x ∈ l, x ≠ h₀ → next' x = if next x = h₀.val + 1 then next h₀ else next x) :
    IndList next' (if hd = h₀.val + 1 then next h₀ else hd) (l.erase h₀) := by
  induction hl with
  | nil => cases hmem
  | @cons h rest hne hrest ih =>
    by_cases heq : h = h₀
    · subst heq
      simp only [↓reduceIte, List.erase_cons_head]
      refine hrest.congr_next fun x hx => ?_
      have hxne : x ≠ h := fun e => hne (e ▸ hx)
      have hnxt_ne : next x ≠ h.val + 1 := fun hn => hne (hrest.mem_of_next_eq hx hn)
      rw [hnext x (List.mem_cons_of_mem h hx) hxne]
      simp only [hnxt_ne, ↓reduceIte]
    · have hval_ne : h.val + 1 ≠ h₀.val + 1 := fun e => heq (Fin.ext (by omega))
      have hmem_r : h₀ ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      simp only [hval_ne, ↓reduceIte, List.erase_cons_tail (show ¬(h == h₀) = true by simp [heq])]
      refine .cons (fun hm => hne (List.mem_of_mem_erase hm)) ?_
      rw [hnext h (List.mem_cons_self ..) heq]
      exact ih hmem_r (fun x hx hxn => hnext x (List.mem_cons_of_mem h hx) hxn)

/-- Doubly-linked list family indexed by `Fin n` over half-edge pool `Fin cap`, backed by
`IndList` plus local predecessor/successor invariants. -/
private structure DLLInv (n cap : ℕ) (head : Fin n → ℕ) (prev next : Fin cap → ℕ)
    (owner : Fin cap → Option (Fin n)) (lists : Fin n → List (Fin cap)) : Prop where
  ind : ∀ v, IndList next (head v) (lists v)
  mem_iff : ∀ v h, h ∈ lists v ↔ owner h = some v
  prev_zero : ∀ v h, owner h = some v → (prev h = 0 ↔ head v = h.val + 1)
  prev_succ : ∀ v h p, owner h = some v → prev h = p + 1 →
    ∃ hp : p < cap, owner ⟨p, hp⟩ = some v ∧ next ⟨p, hp⟩ = h.val + 1
  next_succ : ∀ v h q, owner h = some v → next h = q + 1 →
    ∃ hq : q < cap, owner ⟨q, hq⟩ = some v ∧ prev ⟨q, hq⟩ = h.val + 1
private theorem DLLInv.of_mem_eq {n cap hOff pOff nOff : ℕ} {x y : Data rNS}
    {owner : Fin cap → Option (Fin n)} {lists : Fin n → List (Fin cap)}
    (hh : ∀ a, hOff ≤ a → a < hOff + n → y.mem a = x.mem a)
    (hp : ∀ a, pOff ≤ a → a < pOff + cap → y.mem a = x.mem a)
    (hn : ∀ a, nOff ≤ a → a < nOff + cap → y.mem a = x.mem a)
    (hD : DLLInv n cap (fun v : Fin n => x.mem (hOff + v.val))
      (fun h : Fin cap => x.mem (pOff + h.val))
      (fun h : Fin cap => x.mem (nOff + h.val)) owner lists) :
    DLLInv n cap (fun v : Fin n => y.mem (hOff + v.val))
      (fun h : Fin cap => y.mem (pOff + h.val))
      (fun h : Fin cap => y.mem (nOff + h.val)) owner lists := by
  rw [memSlice_eq hh, memSlice_eq hp, memSlice_eq hn]
  exact hD
private theorem DLLInv.head_bounds {n cap : ℕ} {head : Fin n → ℕ} {prev next : Fin cap → ℕ}
    {owner : Fin cap → Option (Fin n)} {lists : Fin n → List (Fin cap)}
    (hDll : DLLInv n cap head prev next owner lists) (v : Fin n) : head v ≤ cap := by
  have hi := hDll.ind v
  generalize hh : head v = hv at hi
  generalize hl : lists v = L at hi
  cases hi with
  | nil => omega
  | @cons h _ _ _ =>
    have := h.isLt
    omega
private theorem DLLInv.head_mem {n cap : ℕ} {head : Fin n → ℕ} {prev next : Fin cap → ℕ}
    {owner : Fin cap → Option (Fin n)} {lists : Fin n → List (Fin cap)}
    (hDll : DLLInv n cap head prev next owner lists) {v : Fin n} {q : ℕ}
    (hq : head v = q + 1) : ∃ hlt : q < cap, owner ⟨q, hlt⟩ = some v := by
  have hi := hDll.ind v
  rw [hq] at hi
  generalize hv : q + 1 = x at hi
  generalize hl : lists v = L at hi
  cases hi with
  | nil => omega
  | @cons h _ _ _ =>
    have hq_eq : q = h.val := by omega
    subst hq_eq
    exact ⟨h.isLt, (hDll.mem_iff v h).mp (by rw [hl]; simp)⟩
private theorem DLLInv.prev_next_bounds {n cap : ℕ} {head : Fin n → ℕ} {prev next : Fin cap → ℕ}
    {owner : Fin cap → Option (Fin n)} {lists : Fin n → List (Fin cap)}
    (hDll : DLLInv n cap head prev next owner lists) {v : Fin n} {h : Fin cap}
    (ho : owner h = some v) : prev h ≤ cap ∧ next h ≤ cap := by
  constructor
  · cases hp : prev h with
    | zero => omega
    | succ p =>
      obtain ⟨hlt, _, _⟩ := hDll.prev_succ v h p ho hp
      omega
  · cases hq : next h with
    | zero => omega
    | succ q =>
      obtain ⟨hlt, _, _⟩ := hDll.next_succ v h q ho hq
      omega
private theorem DLLInv.push_prev_succ {n cap : ℕ} {head : Fin n → ℕ}
    {prev prev' next next' : Fin cap → ℕ} {owner : Fin cap → Option (Fin n)}
    {lists : Fin n → List (Fin cap)} {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z)
    (hpr : ∀ z, prev' z =
      if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z)
    (v : Fin n) (h : Fin cap) (p : ℕ)
    (ho : Function.update owner h₀ (some v₀) h = some v) (hp : prev' h = p + 1) :
    ∃ hp : p < cap,
      Function.update owner h₀ (some v₀) ⟨p, hp⟩ = some v ∧ next' ⟨p, hp⟩ = h.val + 1 := by
  by_cases hh : h = h₀
  · subst hh
    rw [hpr h] at hp
    simp at hp
  · simp only [Function.update_of_ne hh] at ho
    rw [hpr h] at hp
    simp only [hh, ↓reduceIte] at hp
    by_cases hoh : head v₀ = h.val + 1
    · simp only [hoh, ↓reduceIte] at hp
      obtain ⟨_, hom⟩ := hDll.head_mem hoh
      have hv : v = v₀ := by
        have : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
        rw [this, ho, Option.some.injEq] at hom
        exact hom
      subst hv
      have hp_eq : p = h₀.val := by omega
      subst hp_eq
      refine ⟨h₀.isLt, by simp, ?_⟩
      rw [hnx h₀]
      simp [hoh]
    · simp only [hoh, ↓reduceIte] at hp
      obtain ⟨hlt, hop, hnp⟩ := hDll.prev_succ v h p ho hp
      have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => by
        rw [e, hFresh] at hop
        cases hop
      refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
      rw [hnx]
      simp [hpne, hnp]
private theorem DLLInv.push_next_succ {n cap : ℕ} {head : Fin n → ℕ}
    {prev prev' next next' : Fin cap → ℕ} {owner : Fin cap → Option (Fin n)}
    {lists : Fin n → List (Fin cap)} {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z)
    (hpr : ∀ z, prev' z =
      if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z)
    (v : Fin n) (h : Fin cap) (q : ℕ)
    (ho : Function.update owner h₀ (some v₀) h = some v) (hq : next' h = q + 1) :
    ∃ hq : q < cap,
      Function.update owner h₀ (some v₀) ⟨q, hq⟩ = some v ∧ prev' ⟨q, hq⟩ = h.val + 1 := by
  by_cases hh : h = h₀
  · subst hh
    simp only [Function.update_self, Option.some.injEq] at ho
    subst ho
    rw [hnx h] at hq
    simp only [↓reduceIte] at hq
    obtain ⟨hlt, hoq⟩ := hDll.head_mem hq
    have hqne : (⟨q, hlt⟩ : Fin cap) ≠ h := fun e => by
      rw [e, hFresh] at hoq
      cases hoq
    refine ⟨hlt, by simp [Function.update_of_ne hqne, hoq], ?_⟩
    rw [hpr]
    simp [hqne, hq]
  · simp only [Function.update_of_ne hh] at ho
    rw [hnx h] at hq
    simp only [hh, ↓reduceIte] at hq
    obtain ⟨hlt, hoq, hpq⟩ := hDll.next_succ v h q ho hq
    have hqne : (⟨q, hlt⟩ : Fin cap) ≠ h₀ := fun e => by
      rw [e, hFresh] at hoq
      cases hoq
    have hnot_hd : head v₀ ≠ q + 1 := fun h1 => by
      obtain ⟨_, hom⟩ := hDll.head_mem h1
      have hv : v = v₀ := by
        rw [hoq, Option.some.injEq] at hom
        exact hom
      subst hv
      have := (hDll.prev_zero v ⟨q, hlt⟩ hoq).mpr h1
      omega
    refine ⟨hlt, by simp [Function.update_of_ne hqne, hoq], ?_⟩
    rw [hpr]
    simp [hqne, hnot_hd, hpq]
private theorem DLLInv.push {n cap : ℕ} {head head' : Fin n → ℕ}
    {prev prev' next next' : Fin cap → ℕ} {owner : Fin cap → Option (Fin n)}
    {lists : Fin n → List (Fin cap)} {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hFresh : owner h₀ = none)
    (hhd : ∀ v, head' v = if v = v₀ then h₀.val + 1 else head v)
    (hnx : ∀ z, next' z = if z = h₀ then head v₀ else next z) (hpr : ∀ z, prev' z =
    if z = h₀ then 0 else if head v₀ = z.val + 1 then h₀.val + 1 else prev z) :
    DLLInv n cap head' prev' next' (Function.update owner h₀ (some v₀))
    (Function.update lists v₀ (h₀ :: lists v₀)) := by
  have hnotmem : ∀ v, h₀ ∉ lists v := fun v hm => by
    rw [(hDll.mem_iff v h₀).mp hm] at hFresh
    cases hFresh
  refine ⟨?_, ?_, ?_, hDll.push_prev_succ hFresh hnx hpr, hDll.push_next_succ hFresh hnx hpr⟩
  · intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self, hhd, ↓reduceIte]
      refine .cons (hnotmem v) ?_
      rw [hnx h₀]
      simp only [↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        simp only [show z ≠ h₀ from fun e => hnotmem v (e ▸ hz), ↓reduceIte]
    · simp only [Function.update_of_ne hv, hhd, hv, ↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        simp only [show z ≠ h₀ from fun e => hnotmem v (e ▸ hz), ↓reduceIte]
  · intro v h
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, Option.some.injEq]
      by_cases hv : v = v₀
      · subst hv
        simp
      · simp [Function.update_of_ne hv, hnotmem v, Ne.symm hv]
    · simp only [Function.update_of_ne hh]
      by_cases hv : v = v₀
      · subst hv
        simp [Function.update_self, hh, hDll.mem_iff]
      · simp [Function.update_of_ne hv, hDll.mem_iff]
  · intro v h ho
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, Option.some.injEq] at ho
      subst ho
      simp [hpr, hhd]
    · simp only [Function.update_of_ne hh] at ho
      rw [hpr h, hhd v]
      simp only [hh, ↓reduceIte]
      by_cases hv : v = v₀
      · subst hv
        simp only [↓reduceIte]
        by_cases hoh : head v = h.val + 1
        · simp only [hoh, ↓reduceIte]
          have := Fin.val_ne_of_ne hh
          omega
        · simp only [hoh, ↓reduceIte]
          have hp0 : prev h ≠ 0 := mt (hDll.prev_zero v h ho).mp hoh
          have := Fin.val_ne_of_ne hh
          omega
      · simp only [hv, ↓reduceIte]
        have hnot_oh : head v₀ ≠ h.val + 1 := fun h1 => by
          obtain ⟨_, hom⟩ := hDll.head_mem h1
          have heq : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
          rw [heq, ho, Option.some.injEq] at hom
          exact hv hom
        simp only [hnot_oh, ↓reduceIte]
        exact hDll.prev_zero v h ho
private theorem DLLInv.pop_link_succ {n cap : ℕ} {owner : Fin cap → Option (Fin n)}
    {v₀ : Fin n} {h₀ : Fin cap} (hMem : owner h₀ = some v₀)
    (f g f' g' : Fin cap → ℕ)
    (hf_s : ∀ v h p, owner h = some v → f h = p + 1 →
      ∃ hlt : p < cap, owner ⟨p, hlt⟩ = some v ∧ g ⟨p, hlt⟩ = h.val + 1)
    (hg_s : ∀ v h q, owner h = some v → g h = q + 1 →
      ∃ hlt : q < cap, owner ⟨q, hlt⟩ = some v ∧ f ⟨q, hlt⟩ = h.val + 1)
    (hne_self : f h₀ ≠ h₀.val + 1)
    (hf' : ∀ h, h ≠ h₀ → f' h = if g h₀ = h.val + 1 then f h₀ else f h)
    (hg' : ∀ h, h ≠ h₀ → g' h = if f h₀ = h.val + 1 then g h₀ else g h)
    (v : Fin n) (h : Fin cap) (p : ℕ)
    (ho : Function.update owner h₀ none h = some v) (hp : f' h = p + 1) :
    ∃ hlt : p < cap,
      Function.update owner h₀ none ⟨p, hlt⟩ = some v ∧ g' ⟨p, hlt⟩ = h.val + 1 := by
  have hh : h ≠ h₀ := fun e => by
    rw [e, Function.update_self] at ho
    cases ho
  simp only [Function.update_of_ne hh] at ho
  rw [hf' h hh] at hp
  by_cases hq : g h₀ = h.val + 1
  · simp only [hq, ↓reduceIte] at hp
    obtain ⟨hlt, hop, _⟩ := hf_s v₀ h₀ p hMem hp
    have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => hne_self (by rw [hp, ← e])
    obtain ⟨_, hov, _⟩ := hg_s v₀ h₀ h.val hMem hq
    have hvv : v = v₀ := by
      rw [ho, Option.some.injEq] at hov
      exact hov
    subst hvv
    refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
    rw [hg' _ hpne]
    simp [hp, hq]
  · simp only [hq, ↓reduceIte] at hp
    obtain ⟨hlt, hop, hnp⟩ := hf_s v h p ho hp
    have hpne : (⟨p, hlt⟩ : Fin cap) ≠ h₀ := fun e => hq (by rw [← e]; exact hnp)
    have hp_not : f h₀ ≠ p + 1 := fun h1 =>
      hh (Fin.ext (by have := (hf_s v₀ h₀ p hMem h1).choose_spec.right; omega))
    refine ⟨hlt, by simp [Function.update_of_ne hpne, hop], ?_⟩
    rw [hg' _ hpne]
    simp [hp_not, hnp]
private theorem DLLInv.pop {n cap : ℕ} {head head' : Fin n → ℕ}
    {prev prev' next next' : Fin cap → ℕ} {owner : Fin cap → Option (Fin n)}
    {lists : Fin n → List (Fin cap)} {v₀ : Fin n} {h₀ : Fin cap}
    (hDll : DLLInv n cap head prev next owner lists) (hMem : owner h₀ = some v₀)
    (hhd : ∀ v, head' v = if v = v₀ ∧ prev h₀ = 0 then next h₀ else head v)
    (hnx : ∀ z, next' z = if prev h₀ = z.val + 1 then next h₀ else next z)
    (hpr : ∀ z, prev' z = if next h₀ = z.val + 1 then prev h₀ else prev z) :
    DLLInv n cap head' prev' next' (Function.update owner h₀ none)
    (Function.update lists v₀ ((lists v₀).erase h₀)) := by
  have hmem_l : h₀ ∈ lists v₀ := (hDll.mem_iff v₀ h₀).mpr hMem
  have hne_self_nx : next h₀ ≠ h₀.val + 1 := (hDll.ind v₀).next_ne_self hmem_l
  have hne_self_pr : prev h₀ ≠ h₀.val + 1 := fun hp => by
    obtain ⟨_, _, hnp⟩ := hDll.prev_succ v₀ h₀ h₀.val hMem hp
    exact hne_self_nx hnp
  have hp_iff : ∀ (z : Fin cap) (v : Fin n), owner z = some v →
      (prev h₀ = z.val + 1 ↔ next z = h₀.val + 1) := fun z v hoz =>
    ⟨fun h1 => (hDll.prev_succ v₀ h₀ z.val hMem h1).choose_spec.right,
     fun h1 => (hDll.next_succ v z h₀.val hoz h1).choose_spec.right⟩
  refine ⟨?_, ?_, ?_,
    DLLInv.pop_link_succ hMem prev next prev' next' hDll.prev_succ hDll.next_succ hne_self_pr
      (fun h _ => hpr h) (fun h _ => hnx h),
    DLLInv.pop_link_succ hMem next prev next' prev' hDll.next_succ hDll.prev_succ hne_self_nx
      (fun h _ => hnx h) (fun h _ => hpr h)⟩
  · intro v
    by_cases hv : v = v₀
    · subst hv
      simp only [Function.update_self, hhd, true_and]
      have hheq : (if prev h₀ = 0 then next h₀ else head v) =
          (if head v = h₀.val + 1 then next h₀ else head v) := by
        by_cases h0 : prev h₀ = 0
        · simp [h0, (hDll.prev_zero v h₀ hMem).mp h0]
        · have h1 : head v ≠ h₀.val + 1 := mt (hDll.prev_zero v h₀ hMem).mpr h0
          simp [h0, h1]
      rw [hheq]
      exact (hDll.ind v).erase_node hmem_l fun z hz _ => by
        rw [hnx z]
        simp only [hp_iff z v ((hDll.mem_iff v z).mp hz)]
    · simp only [Function.update_of_ne hv]
      rw [hhd v]
      simp only [hv, false_and, ↓reduceIte]
      exact (hDll.ind v).congr_next fun z hz => by
        rw [hnx z]
        have hnp : prev h₀ ≠ z.val + 1 := fun h1 => by
          obtain ⟨_, hoz, _⟩ := hDll.prev_succ v₀ h₀ z.val hMem h1
          have := (hDll.mem_iff v z).mp hz
          rw [hoz, Option.some.injEq] at this
          exact hv this.symm
        simp only [hnp, ↓reduceIte]
  · intro v h
    by_cases hh : h = h₀
    · subst hh
      simp only [Function.update_self, reduceCtorEq, iff_false]
      by_cases hv : v = v₀
      · subst hv
        simp only [Function.update_self]
        exact fun hm => by
          have hnd := (hDll.ind v).nodup
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem_l
          rw [hsp] at hnd hm
          have hnp : h ∉ pre := fun hp =>
            (List.nodup_append.mp hnd).right.right h hp h (List.mem_cons_self ..) rfl
          rw [List.erase_append_right _ hnp, List.erase_cons_head] at hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hnp h1
          · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).right.left).left h2
      · simp [Function.update_of_ne hv, hDll.mem_iff, hMem, Ne.symm hv]
    · simp only [Function.update_of_ne hh]
      by_cases hv : v = v₀
      · subst hv
        simp [Function.update_self, List.mem_erase_of_ne hh, hDll.mem_iff]
      · simp [Function.update_of_ne hv, hDll.mem_iff]
  · intro v h ho
    have hh : h ≠ h₀ := fun e => by
      rw [e, Function.update_self] at ho
      cases ho
    simp only [Function.update_of_ne hh] at ho
    rw [hpr h, hhd v]
    by_cases hq : next h₀ = h.val + 1
    · obtain ⟨_, hov, hp_h⟩ := hDll.next_succ v₀ h₀ h.val hMem hq
      have hvv : v = v₀ := by
        rw [ho, Option.some.injEq] at hov
        exact hov
      subst hvv
      simp only [hq, ↓reduceIte, true_and]
      by_cases hp0 : prev h₀ = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte, false_iff]
        intro h1
        have h2 : prev h = 0 := (hDll.prev_zero v h ho).mpr h1
        have h3 : (⟨h.val, h.isLt⟩ : Fin cap) = h := rfl
        rw [h3, h2] at hp_h
        omega
    · simp only [hq, ↓reduceIte]
      by_cases hv : v = v₀ ∧ prev h₀ = 0
      · simp only [hv, and_self, ↓reduceIte]
        have hhd0 : head v = h₀.val + 1 := hv.left ▸ (hDll.prev_zero v₀ h₀ hMem).mp hv.right
        have hp_ne : prev h ≠ 0 := fun h0 => hh (Fin.ext (by
          have := (hDll.prev_zero v h ho).mp h0
          omega))
        exact ⟨fun h0 => absurd h0 hp_ne, fun h1 => absurd h1 hq⟩
      · simp only [hv, ↓reduceIte]
        exact hDll.prev_zero v h ho
private theorem nsDllPushCode_exec {n mCap w base : ℕ} (isFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {v₀ : Fin n} {h₀ : Fin (2 * mCap)} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hOwn : x.regs nsT3 = v₀.val) (hNod : x.regs nsT4 = h₀.val) (hDll : DLLInv n (2 * mCap)
    (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
    h.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
    h.val)) owner lists) (hFresh : owner h₀ = none) :
    ∃ y, ExecWithin w (nsDllPushCode isFree) x y 14 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧ (∀ a,
    (if isFree then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a) → y.mem a = x.mem a) ∧ DLLInv n (2 * mCap)
    (fun v => y.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
    h.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
    h.val)) (Function.update owner h₀ (some v₀)) (Function.update lists v₀ (h₀ :: lists v₀)) := by
  have hv₀ := v₀.isLt
  have hh₀ := h₀.isLt
  have hhd_le := hDll.head_bounds v₀
  have hne_oh : x.mem ((if isFree then base + 3 * n else base + 2 * n) + v₀.val) ≠ h₀.val + 1 :=
    fun h1 => by
      have h1' : (fun v : Fin n => x.mem ((if isFree then base + 3 * n else base + 2 * n) +
        v.val)) v₀ = h₀.val + 1 := h1
      obtain ⟨_, ho⟩ := hDll.head_mem h1'
      have : (⟨h₀.val, h₀.isLt⟩ : Fin (2 * mCap)) = h₀ := rfl
      rw [this, hFresh] at ho
      cases ho
  cases isFree <;>
  · simp only [nsDllPushCode, Bool.false_eq_true, ↓reduceIte] at hDll hhd_le hne_oh ⊢
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec [hbr.regs_zeroP, hbr.regs_oneP, hbr.regs_adjHeadBase,
      hbr.regs_adjPrevBase, hbr.regs_adjNextBase, hbr.regs_freeHeadBase,
      hbr.regs_freePrevBase, hbr.regs_freeNextBase, hOwn, hNod]
    all_goals
      intro hby
      refine ⟨by omega, hby, fun i h1 h2 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2],
        fun a ha => by rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> wram_simp,
        hDll.push hFresh (fun v => ?_) (fun z => ?_) (fun z => ?_)⟩
      · by_cases hv : v = v₀
        · subst hv
          simp only [↓reduceIte]
          wram_simp
        · have := Fin.val_ne_of_ne hv
          simp only [hv, ↓reduceIte]
          wram_simp
      · by_cases hz : z = h₀
        · subst hz
          simp only [↓reduceIte]
          wram_simp
        · have := Fin.val_ne_of_ne hz
          simp only [hz, ↓reduceIte]
          wram_simp
      · by_cases hz : z = h₀
        · subst hz
          simp only [↓reduceIte]
          wram_simp
        · have hzne := Fin.val_ne_of_ne hz
          simp only [hz, ↓reduceIte]
          split_ifs with hoh
          · first | omega | (rw [hoh]; wram_simp)
          · wram_simp
private theorem nsDllPopCode_exec {n mCap w base : ℕ} (isFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {v₀ : Fin n} {h₀ : Fin (2 * mCap)} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hOwn : x.regs nsT3 = v₀.val) (hNod : x.regs nsT4 = h₀.val) (hDll : DLLInv n (2 * mCap)
    (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
    h.val))
    (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
    h.val)) owner lists) (hMem : owner h₀ = some v₀) :
    ∃ y, ExecWithin w (nsDllPopCode isFree) x y 15 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsT5 → i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧ (∀ a,
    (if isFree then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a) → y.mem a = x.mem a) ∧ DLLInv n (2 * mCap)
    (fun v => y.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
    h.val))
    (fun h => y.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
    h.val)) (Function.update owner h₀ none) (Function.update lists v₀ ((lists v₀).erase h₀)) := by
  have hv₀ := v₀.isLt
  have hh₀ := h₀.isLt
  obtain ⟨hp_le, hq_le⟩ := hDll.prev_next_bounds hMem
  cases isFree <;>
  · simp only [nsDllPopCode, Bool.false_eq_true, ↓reduceIte] at hDll hp_le hq_le ⊢
    refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec [hbr.regs_zeroP, hbr.regs_oneP, hbr.regs_adjHeadBase,
      hbr.regs_adjPrevBase, hbr.regs_adjNextBase, hbr.regs_freeHeadBase,
      hbr.regs_freePrevBase, hbr.regs_freeNextBase, hOwn, hNod]
    all_goals
      intro hby
      refine ⟨by omega, hby, fun i h1 h2 h3 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
            Data.set_regs_of_ne h3],
        fun a ha => by rcases ha with ha | ⟨ha1, ha2⟩ | ha <;> wram_simp,
        hDll.pop hMem (fun v => ?_) (fun z => ?_) (fun z => ?_)⟩
      · by_cases hv : v = v₀
        · subst hv
          split_ifs with h1 <;> first | omega | wram_simp
        · have := Fin.val_ne_of_ne hv
          simp only [hv, false_and, ↓reduceIte]
          wram_simp
      · split_ifs with h1 <;> first | omega | (rw [h1]; wram_simp) | wram_simp
      · split_ifs with h1 <;> first | omega | (rw [h1]; wram_simp) | wram_simp
private def nsAdjOwner {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (h : Fin (2 * mCap)) : Option (Fin n) :=
  match handles ⟨h.val / 2, by omega⟩ with
  | none => none
  | some e => if h.val % 2 = 0 then some e.lo else some e.hi
private def nsFreeOwner {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vfree : Fin n → Bool) (h : Fin (2 * mCap)) : Option (Fin n) :=
  match handles ⟨h.val / 2, by omega⟩ with
  | none => none
  | some e =>
    if h.val % 2 = 0 then (if vfree e.hi then some e.lo else none)
    else (if vfree e.lo then some e.hi else none)
private theorem nsAdjOwner_twin_div {mCap : ℕ} (h : Fin (2 * mCap)) :
    (nsTwinFin h).val / 2 = h.val / 2 := by
  have := h.isLt
  simp only [nsTwinFin]
  split_ifs <;> simp <;> omega

/-- Graph-structure invariant for Neiman-Solomon: active-edge swap-array bijection, half-edge
targets `heTo`, `adj` DLL with exact vertex degrees, and `freeNbrs` DLL for `vfree`. -/
private structure NSGraphInv (n mCap base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (vfree : Fin n → Bool)
    (x : Data rNS) : Prop where
  handles_inj : ∀ e₁ e₂ e, handles e₁ = some e → handles e₂ = some e → e₁ = e₂
  mCur_eq : x.regs nsMCur = (Finset.univ.filter fun eid : Fin mCap => (handles eid).isSome).card
  act_lt : ∀ i < x.regs nsMCur, nsActOf n base x i < mCap
  act_mem : ∀ i (hi : i < x.regs nsMCur), (handles ⟨nsActOf n base x i, act_lt i hi⟩).isSome ∧
    nsPosOf n mCap base x ⟨nsActOf n base x i, act_lt i hi⟩ = i
  pos_mem : ∀ eid : Fin mCap, (handles eid).isSome → nsPosOf n mCap base x eid < x.regs nsMCur ∧
    nsActOf n base x (nsPosOf n mCap base x eid) = eid.val
  heTo_eq : ∀ eid e, handles eid = some e →
    nsHeToOf n mCap base x ⟨2 * eid.val, by omega⟩ = e.hi.val ∧
    nsHeToOf n mCap base x ⟨2 * eid.val + 1, by omega⟩ = e.lo.val
  vfree_eq : ∀ u : Fin n, nsVFreeOf n base x u = if vfree u then 0 else 1
  adj_dll : ∃ adjLists, DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists ∧
    ∀ v, nsDegOf n base x v = (adjLists v).length
  free_dll : ∃ freeLists, DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) (nsFreeOwner handles vfree) freeLists

/-- Matching-array invariant decoupled from graph/DLL memory. -/
private structure NSMateInv (n mCap base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (mate : Fin n → Option (Fin n))
    (x : Data rNS) : Prop where
  mate_eq : ∀ u : Fin n, nsMateOf base x u = match mate u with | none => 0 | some v => v.val + 1
  matchCnt_eq : 2 * x.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (mate u).isSome).card
  mate_symm : ∀ u v, mate u = some v → mate v = some u
  mate_irrefl : ∀ u, mate u ≠ some u
  mate_mem : ∀ u v (h : u < v), mate u = some v → ∃ eid, handles eid = some ⟨u, v, h⟩

/-- Full quiescent representation invariant for `NeimanSolomon` at `(n, mCap, w, base)`. -/
private def NSInv (n mCap w base : ℕ) (s : DynamicMatchingHandleState n mCap)
    (x : Data rNS) : Prop :=
  x.Bounded w ∧ NSBaseRegs n mCap base x ∧
  x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1 ∧ x.regs nsMCur ≤ 2 * x.regs nsMEpoch ∧
  x.regs nsMEpoch ≤ 2 * x.regs nsMCur ∧
  NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x ∧
  NSMateInv n mCap base s.handles s.mate x ∧
  (∀ u : Fin n, s.mate u = none → nsDegOf n base x u ≤ 2 * x.regs nsDelta)
private theorem nsGraphInv_of_mem {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x y : Data rNS}
    (hmc : y.regs nsMCur = x.regs nsMCur)
    (hmem : ∀ a, base + n ≤ a → a < base + neimanSolomonSpace n mCap → y.mem a = x.mem a)
    (hG : NSGraphInv n mCap base handles vfree x) : NSGraphInv n mCap base handles vfree y := by
  have hm (a : ℕ) (h1 : base + n ≤ a) (h2 : a < base + 5 * n + 12 * mCap) : y.mem a = x.mem a :=
    hmem a h1 (by unfold neimanSolomonSpace; omega)
  have hact : ∀ i < x.regs nsMCur, nsActOf n base y i = nsActOf n base x i := fun i hi => by
    have hmle : x.regs nsMCur ≤ mCap := by
      rw [hG.mCur_eq]
      exact (Finset.card_le_univ _).trans (by simp)
    exact hm _ (by omega) (by omega)
  have hpos : nsPosOf n mCap base y = nsPosOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hto : nsHeToOf n mCap base y = nsHeToOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hvf : nsVFreeOf n base y = nsVFreeOf n base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  have hdeg : nsDegOf n base y = nsDegOf n base x :=
    memSlice_eq fun a h1 h2 => hm a (by omega) (by omega)
  obtain ⟨adjL, hAdjD, hAdjLen⟩ := hG.adj_dll
  obtain ⟨freeL, hFreeD⟩ := hG.free_dll
  refine ⟨hG.handles_inj, hmc.trans hG.mCur_eq,
    fun i hi => by
      rw [hmc] at hi
      rw [hact i hi]
      exact hG.act_lt i hi,
    fun i hi => by
      have hi' : i < x.regs nsMCur := hmc ▸ hi
      simpa only [hact i hi', hpos] using hG.act_mem i hi',
    fun eid he => by
      have hpm := hG.pos_mem eid he
      refine ⟨?_, ?_⟩
      · rw [hmc, hpos]
        exact hpm.left
      · rw [hpos, hact _ hpm.left]
        exact hpm.right,
    fun eid e he => by
      rw [hto]
      exact hG.heTo_eq eid e he,
    fun u => by
      rw [hvf]
      exact hG.vfree_eq u,
    ⟨adjL, DLLInv.of_mem_eq (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega)) hAdjD,
      fun v => by
        rw [hdeg]
        exact hAdjLen v⟩,
    ⟨freeL, DLLInv.of_mem_eq (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega))
        (fun a h1 h2 => hm a (by omega) (by omega)) hFreeD⟩⟩
private theorem nsMateInv_of_mem {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt)
    (hmem : ∀ a, base ≤ a → a < base + n → y.mem a = x.mem a)
    (hM : NSMateInv n mCap base handles mate x) : NSMateInv n mCap base handles mate y :=
  ⟨fun u => (hmem _ (by omega) (by have := u.isLt; omega)).trans (hM.mate_eq u),
   hmc.symm ▸ hM.matchCnt_eq, hM.mate_symm, hM.mate_irrefl, hM.mate_mem⟩
private theorem nsInv_supported {n mCap w base : ℕ} {s : DynamicMatchingHandleState n mCap}
    {x x' : Data rNS} (hreg : ∀ i : Fin rNS, nsInputReg i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk base (neimanSolomonSpace n mCap)).footprint, x'.mem a = x.mem a)
    (hb' : x'.Bounded w) (h : NSInv n mCap w base s x) : NSInv n mCap w base s x' := by
  obtain ⟨_, hbr, hdel, hle1, hle2, hG, hM, hdeg⟩ := h
  have hm (a : ℕ) (h1 : base ≤ a) (h2 : a < base + neimanSolomonSpace n mCap) :
      x'.mem a = x.mem a := hmem a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  have hr_mc : x'.regs nsMCur = x.regs nsMCur := hreg nsMCur (by decide)
  have hr_me : x'.regs nsMEpoch = x.regs nsMEpoch := hreg nsMEpoch (by decide)
  have hr_dl : x'.regs nsDelta = x.regs nsDelta := hreg nsDelta (by decide)
  have hr_mt : x'.regs nsMatchCnt = x.regs nsMatchCnt := hreg nsMatchCnt (by decide)
  refine ⟨hb', nsBaseRegs_of_eq hbr (fun i hi => hreg i (by simp [nsInputReg]; omega)), ?_, ?_, ?_,
    nsGraphInv_of_mem hr_mc (fun a h1 h2 => hm a (by omega) h2) hG,
    nsMateInv_of_mem hr_mt (fun a h1 h2 => hm a h1 (by unfold neimanSolomonSpace; omega)) hM, ?_⟩
  · rw [hr_dl, hr_me]
    exact hdel
  · rw [hr_mc, hr_me]
    exact hle1
  · rw [hr_mc, hr_me]
    exact hle2
  · intro u hu
    rw [hr_dl]
    change x'.mem (base + n + u.val) ≤ _
    rw [hm _ (by omega) (by unfold neimanSolomonSpace; have := u.isLt; omega)]
    exact hdeg u hu
private theorem neimanSolomonPotential_supported {x x' : Data rNS}
    (hreg : ∀ i : Fin rNS, nsInputReg i = false → x'.regs i = x.regs i) :
    neimanSolomonPotential x' = neimanSolomonPotential x := by
  simp only [neimanSolomonPotential, hreg nsMCur (by decide), hreg nsMEpoch (by decide)]
private theorem nsGraphInv_mCur_le {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) : x.regs nsMCur ≤ mCap := by
  rw [hG.mCur_eq]
  exact (Finset.card_le_univ _).trans (by simp)
private theorem nsGraphInv_sum_deg {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) :
    ∑ v : Fin n, nsDegOf n base x v = 2 * x.regs nsMCur := by
  obtain ⟨adjLists, hDll, hdeg⟩ := hG.adj_dll
  have hcard : ∀ v : Fin n, nsDegOf n base x v =
      (Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v).card := by
    intro v
    rw [hdeg v, ← List.toFinset_card_of_nodup (hDll.ind v).nodup]
    congr 1
    ext h
    simp [hDll.mem_iff]
  simp_rw [hcard]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun v : Fin n =>
        Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v) :=
    fun u _ v _ huv => by
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
      intro h hu hv
      rw [hu, Option.some.injEq] at hv
      exact huv hv
  rw [← Finset.card_biUnion hdisj]
  have hbi : (Finset.univ.biUnion fun v : Fin n =>
      Finset.univ.filter fun h : Fin (2 * mCap) => nsAdjOwner handles h = some v) =
      Finset.univ.filter fun h : Fin (2 * mCap) => (handles ⟨h.val / 2, by omega⟩).isSome := by
    ext h
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    cases hopt : handles ⟨h.val / 2, by omega⟩ with
    | none => simp [nsAdjOwner, hopt]
    | some e => by_cases hp : h.val % 2 = 0 <;> simp [nsAdjOwner, hopt, hp]
  rw [hbi, hG.mCur_eq]
  let S := Finset.univ.filter fun eid : Fin mCap => (handles eid).isSome
  let f0 (eid : Fin mCap) : Fin (2 * mCap) := ⟨2 * eid.val, by omega⟩
  let f1 (eid : Fin mCap) : Fin (2 * mCap) := ⟨2 * eid.val + 1, by omega⟩
  have hunion : (Finset.univ.filter fun h : Fin (2 * mCap) =>
      (handles ⟨h.val / 2, by omega⟩).isSome) = S.image f0 ∪ S.image f1 := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, S, f0, f1]
    constructor
    · intro hh
      by_cases hp : h.val % 2 = 0
      · exact Or.inl ⟨⟨h.val / 2, by omega⟩, hh, Fin.ext (by dsimp; omega)⟩
      · exact Or.inr ⟨⟨h.val / 2, by omega⟩, hh, Fin.ext (by dsimp; omega)⟩
    · rintro (⟨eid, he, rfl⟩ | ⟨eid, he, rfl⟩)
      · have : (⟨(2 * eid.val) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
        simpa [this] using he
      · have : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
        simpa [this] using he
  have hdj : Disjoint (S.image f0) (S.image f1) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_image, f0, f1] at h1 h2
    obtain ⟨e1, _, rfl⟩ := h1
    obtain ⟨e2, _, hEq⟩ := h2
    have := congrArg Fin.val hEq
    dsimp at this
    omega
  have hf0 : Function.Injective f0 := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [f0] at this; omega)
  have hf1 : Function.Injective f1 := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [f1] at this; omega)
  rw [hunion, Finset.card_union_of_disjoint hdj,
    Finset.card_image_of_injective S hf0, Finset.card_image_of_injective S hf1]
  change S.card + S.card = 2 * S.card
  omega
private theorem nsGraphInv_deg_le {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (v : Fin n) :
    nsDegOf n base x v ≤ 2 * x.regs nsMCur :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
    (nsGraphInv_sum_deg hG).le
/-- Standalone register argument encoding for `DynamicMatchingOp` in `neimanSolomonSubroutine`:
2-bit tag in registers `23..24` and operands in `25..27`. -/
@[expose] def neimanSolomonEncode {n mCap : ℕ} : DynamicMatchingOp n mCap → Fin rNS → ℕ
  | .matchingSize => fun _ => 0
  | .matchedMate u => fun i =>
      if i = ⟨24, by decide⟩ then 1 else if i = ⟨25, by decide⟩ then u.val else 0
  | .insertEdge eid e => fun i =>
      if i = ⟨23, by decide⟩ then 1 else if i = ⟨25, by decide⟩ then eid.val
      else if i = ⟨26, by decide⟩ then e.lo.val else if i = ⟨27, by decide⟩ then e.hi.val else 0
  | .deleteEdge eid => fun i =>
      if i = ⟨23, by decide⟩ then 1 else if i = ⟨24, by decide⟩ then 1
      else if i = ⟨25, by decide⟩ then eid.val else 0

/-- Register argument-matching predicate for inline `neimanSolomonSubroutine` calls. -/
@[expose] def neimanSolomonArgMatch {n mCap : ℕ} :
    DynamicMatchingOp n mCap → (Fin rNS → ℕ) → Prop
  | .matchingSize => fun regs => regs ⟨23, by decide⟩ = 0 ∧ regs ⟨24, by decide⟩ = 0
  | .matchedMate u => fun regs =>
      regs ⟨23, by decide⟩ = 0 ∧ regs ⟨24, by decide⟩ ≠ 0 ∧ regs ⟨25, by decide⟩ = u.val
  | .insertEdge eid e => fun regs =>
      regs ⟨23, by decide⟩ ≠ 0 ∧ regs ⟨24, by decide⟩ = 0 ∧ regs ⟨25, by decide⟩ = eid.val ∧
      regs ⟨26, by decide⟩ = e.lo.val ∧ regs ⟨27, by decide⟩ = e.hi.val
  | .deleteEdge eid => fun regs =>
      regs ⟨23, by decide⟩ ≠ 0 ∧ regs ⟨24, by decide⟩ ≠ 0 ∧ regs ⟨25, by decide⟩ = eid.val

/-- Output register decoder for `neimanSolomonSubroutine`: register `28`
(`neimanSolomonSubroutine.output`) returns the matching cardinality for `matchingSize` and `0` /
`v + 1` for `matchedMate`. -/
@[expose] def neimanSolomonDecode {n mCap : ℕ} :
    (o : DynamicMatchingOp n mCap) → (Fin rNS → ℕ) → Option o.Result
  | .insertEdge _ _, _ => some PUnit.unit
  | .deleteEdge _, _ => some PUnit.unit
  | .matchingSize, regs => some (regs ⟨28, by decide⟩)
  | .matchedMate _, regs =>
      if regs ⟨28, by decide⟩ = 0 then some none
      else if h : regs ⟨28, by decide⟩ - 1 < n then
        some (some ⟨regs ⟨28, by decide⟩ - 1, h⟩)
      else none
private theorem nsArguments_fit {n mCap w : ℕ} (hVal : Fits w (4 * n + 4 * mCap + 32))
    (o : DynamicMatchingOp n mCap) (i : Fin rNS) : Fits w (neimanSolomonEncode o i) := by
  cases o with
  | matchingSize => exact hVal.of_le (by simp [neimanSolomonEncode])
  | matchedMate u =>
    simp only [neimanSolomonEncode]
    split_ifs <;> exact hVal.of_le (by have := u.isLt; omega)
  | insertEdge eid e =>
    simp only [neimanSolomonEncode]
    have := eid.isLt
    have := e.lo.isLt
    have := e.hi.isLt
    split_ifs <;> exact hVal.of_le (by omega)
  | deleteEdge eid =>
    simp only [neimanSolomonEncode]
    split_ifs <;> exact hVal.of_le (by have := eid.isLt; omega)
private theorem nsEncode_matches {n mCap : ℕ} (o : DynamicMatchingOp n mCap) (regs : Fin rNS → ℕ) :
    neimanSolomonArgMatch o
      (fun i => if nsInputReg i then neimanSolomonEncode o i else regs i) := by
  cases o <;> simp [neimanSolomonArgMatch, neimanSolomonEncode, nsInputReg]
private theorem nsIncCur_eval {w : ℕ} {x : Data rNS} (h1 : x.regs nsO = 1)
    (hfit : Fits w (x.regs nsCur + 1)) :
    neimanSolomonSubroutine.incCur.eval w x = some (x.set nsCur (x.regs nsCur + 1)) := by
  simp [neimanSolomonSubroutine, Op.eval_exactBin, BinOp.evalExact, Data.put, h1, hfit]
private theorem nsAllocSpan_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) {x : Data rNS}
    (hfr : x.regs nsFrontier = base)
    (hpar : ∀ j : Fin 2, x.regs (neimanSolomonSubroutine.initParams j) = ![n, mCap] j) :
    ∃ x₁, ExecWithin w nsAllocSpan x x₁ 18 ∧ x₁.mem = x.mem ∧
    x₁.regs nsBase = base ∧ x₁.regs nsFrontier = base + neimanSolomonSpace n mCap ∧
    (∀ j : Fin 2, x₁.regs (neimanSolomonSubroutine.initParams j) = ![n, mCap] j) := by
  have hn : x.regs nsN = n := by simpa [neimanSolomonSubroutine] using hpar 0
  have hm : x.regs nsMCap = mCap := by simpa [neimanSolomonSubroutine] using hpar 1
  wram_exec [nsAllocSpan, hfr, hn, hm]
  · refine ⟨rfl, by wram_simp, by wram_simp [neimanSolomonSpace]; omega, fun j => ?_⟩
    fin_cases j <;> first | exact hn | exact hm
private theorem nsInitSetup_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x₁ : Data rNS}
    (hb : x₁.Bounded w) (hba : x₁.regs nsBase = base)
    (hfr : x₁.regs nsFrontier = base + neimanSolomonSpace n mCap)
    (hpar : ∀ j : Fin 2, x₁.regs (neimanSolomonSubroutine.initParams j) = ![n, mCap] j)
    (hz : ∀ a ∈ (Block.mk base (neimanSolomonSpace n mCap)).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w nsInitSetup x₁ y 20 ∧ y.regs nsFrontier = base + neimanSolomonSpace n mCap ∧
    NSInv n mCap w base (DynamicMatchingHandleState.empty n mCap) y ∧
    neimanSolomonPotential y ≤ 0 ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x₁.mem y.mem := by
  have hn : x₁.regs nsN = n := by simpa [neimanSolomonSubroutine] using hpar 0
  have hm : x₁.regs nsMCap = mCap := by simpa [neimanSolomonSubroutine] using hpar 1
  have hz0 (a : ℕ) (h1 : base ≤ a) (h2 : a < base + neimanSolomonSpace n mCap) : x₁.mem a = 0 :=
    hz a (by simp only [Block.mem_footprint, Block.Owns]; omega)
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [nsInitSetup, hn, hm, hba]
  · intro hby
    refine ⟨le_rfl, by wram_simp [hfr], ?_,
      by
        simp only [neimanSolomonPotential]
        wram_simp
        omega,
      Modifies.refl _ _⟩
    refine ⟨hby, ?_, by wram_simp; simp, by wram_simp, by wram_simp, ?_, ?_, fun u _ => by
      change x₁.mem (base + n + u.val) ≤ _
      have := u.isLt
      rw [hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)]
      omega⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals wram_simp [hn, hm, hba, hfr]
      all_goals omega
    · refine ⟨fun _ _ _ h => (nomatch h),
        by
          wram_simp
          simp [DynamicMatchingHandleState.empty],
        fun i hi => by wram_simp at hi,
        fun i hi => by wram_simp at hi,
        fun _ h => by simp [DynamicMatchingHandleState.empty] at h,
        fun _ _ h => (nomatch h),
        fun u => by
          change x₁.mem (base + 4 * n + u.val) = _
          have := u.isLt
          rw [hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)]
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        ⟨fun _ => [], ⟨fun v => by
            change IndList _ (x₁.mem (base + 2 * n + v.val)) []
            have := v.isLt
            rw [hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)]
            exact .nil,
          fun _ _ => by simp [nsAdjOwner, DynamicMatchingHandleState.empty],
          fun _ _ h => by simp [nsAdjOwner, DynamicMatchingHandleState.empty] at h,
          fun _ _ _ h => by simp [nsAdjOwner, DynamicMatchingHandleState.empty] at h,
          fun _ _ _ h => by simp [nsAdjOwner, DynamicMatchingHandleState.empty] at h⟩,
          fun v => by
            change x₁.mem (base + n + v.val) = 0
            have := v.isLt
            exact hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)⟩,
        ⟨fun _ => [], ⟨fun v => by
            change IndList _ (x₁.mem (base + 3 * n + v.val)) []
            have := v.isLt
            rw [hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)]
            exact .nil,
          fun _ _ => by simp [nsFreeOwner, DynamicMatchingHandleState.empty],
          fun _ _ h => by simp [nsFreeOwner, DynamicMatchingHandleState.empty] at h,
          fun _ _ _ h => by simp [nsFreeOwner, DynamicMatchingHandleState.empty] at h,
          fun _ _ _ h => by simp [nsFreeOwner, DynamicMatchingHandleState.empty] at h⟩⟩⟩
    · refine ⟨fun u => by
          change x₁.mem (base + u.val) = _
          have := u.isLt
          rw [hz0 _ (by omega) (by unfold neimanSolomonSpace; omega)]
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        by
          wram_simp
          simp [DynamicMatchingHandleState.empty, DynamicMatchingState.empty],
        fun _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
private theorem nsMatchedMateCode_exec {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (u : Fin n)
    (hinv : NSInv n mCap w base s x) (harg : x.regs nsArg0 = u.val) :
    ∃ y, Exec w nsMatchedMateCode x y 2 ∧ y.mem = x.mem ∧
    neimanSolomonDecode (mCap := mCap) (.matchedMate u) y.regs = some (s.mate u) ∧
    NSInv n mCap w base s y ∧ neimanSolomonPotential y = neimanSolomonPotential x := by
  have hb := hinv.left
  have hbr := hinv.right.left
  have hM := hinv.right.right.right.right.right.right.left
  have hu := u.isLt
  have hfit : Fits w (base + u.val) :=
    (hbr.regs_frontier ▸ hb.left nsFrontier).of_le (by unfold neimanSolomonSpace; omega)
  let x₁ := x.set nsT0 (base + u.val)
  let x₂ := x₁.set nsOut (x.mem (base + u.val))
  have he1 : Exec w (.op (.exactBin .add nsT0 nsMateBase nsArg0)) x x₁ 1 :=
    Exec.op
      (by simp [Op.eval_exactBin, BinOp.evalExact, Data.put, hbr.regs_mateBase, harg, hfit, x₁])
  have he2 : Exec w (.op (B := .exact) (.load nsOut nsT0)) x₁ x₂ 1 :=
    Exec.op (by simp [Op.eval_load, x₁, x₂])
  have hreg : ∀ i : Fin rNS, nsInputReg i = false → x₂.regs i = x.regs i := fun i hi => by
    have h1 : i ≠ nsOut := fun h => by
      subst h
      simp [nsInputReg] at hi
    have h2 : i ≠ nsT0 := fun h => by
      subst h
      simp [nsInputReg] at hi
    simp only [x₂, x₁, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
  have hbx₂ : x₂.Bounded w := ⟨fun i => by
    dsimp only [x₂, x₁]
    by_cases h1 : i = nsOut
    · subst h1
      simpa using hb.right (base + u.val)
    · rw [Data.set_regs_of_ne h1]
      by_cases h2 : i = nsT0
      · subst h2
        simpa using hfit
      · rw [Data.set_regs_of_ne h2]
        exact hb.left i, hb.right⟩
  refine ⟨x₂, he1.seq he2, rfl, ?_, nsInv_supported hreg (fun _ _ => rfl) hbx₂ hinv,
    neimanSolomonPotential_supported hreg⟩
  have hmu : x.mem (base + u.val) = match s.mate u with | none => 0 | some v => v.val + 1 :=
    hM.mate_eq u
  simp only [neimanSolomonDecode, x₂, Data.set_regs_self]
  cases hm : s.mate u with
  | none =>
    rw [hm] at hmu
    simp [hmu]
  | some v =>
    rw [hm] at hmu
    simp [hmu, v.isLt]
private theorem nsMatchingSizeCode_exec {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (hinv : NSInv n mCap w base s x) :
    ∃ y, Exec w nsMatchingSizeCode x y 1 ∧ y.mem = x.mem ∧
    y.regs nsOut = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2 ∧
    NSInv n mCap w base s y ∧ neimanSolomonPotential y = neimanSolomonPotential x := by
  have hb := hinv.left
  have hM := hinv.right.right.right.right.right.right.left
  let y := x.set nsOut (x.regs nsMatchCnt)
  have he : Exec w nsMatchingSizeCode x y 1 := Exec.op (by simp [Op.eval_copy, y])
  have hreg : ∀ i : Fin rNS, nsInputReg i = false → y.regs i = x.regs i := fun i hi => by
    have h1 : i ≠ nsOut := fun h => by
      subst h
      simp [nsInputReg] at hi
    exact Data.set_regs_of_ne h1 _
  have hby : y.Bounded w := ⟨fun i => by
    dsimp only [y]
    by_cases h1 : i = nsOut
    · subst h1
      simpa using hb.left nsMatchCnt
    · rw [Data.set_regs_of_ne h1]
      exact hb.left i, hb.right⟩
  refine ⟨y, he, rfl, ?_, nsInv_supported hreg (fun _ _ => rfl) hby hinv,
    neimanSolomonPotential_supported hreg⟩
  simp only [y, Data.set_regs_self]
  have := hM.matchCnt_eq
  omega

/-! ### Neiman-Solomon Free-List Maintenance, Matching Updates, and Epoch Rebuilds -/
private theorem nsFreeOwner_adj_twin {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {h : Fin (2 * mCap)} (hown : nsAdjOwner handles h = some u) :
    ∃ (e : UndirectedEdge n), handles ⟨h.val / 2, by omega⟩ = some e ∧
    nsAdjOwner handles (nsTwinFin h) = some (if h.val % 2 = 0 then e.hi else e.lo) ∧
    nsFreeOwner handles vfree (nsTwinFin h) =
    (if vfree u then some (if h.val % 2 = 0 then e.hi else e.lo) else none) := by
  simp only [nsAdjOwner] at hown
  cases hopt : handles ⟨h.val / 2, by omega⟩ with
  | none => simp [hopt] at hown
  | some e =>
    rw [hopt] at hown
    have hdiv : (⟨(nsTwinFin h).val / 2, by omega⟩ : Fin mCap) = ⟨h.val / 2, by omega⟩ :=
      Fin.ext (nsAdjOwner_twin_div h)
    by_cases hp : h.val % 2 = 0
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hown
      have hp' : (nsTwinFin h).val % 2 ≠ 0 := by
        rw [nsTwinFin_val]
        simp only [hp, ↓reduceIte]
        omega
      refine ⟨e, rfl, ?_, ?_⟩
      · simp [nsAdjOwner, hdiv, hopt, hp, hp']
      · simp [nsFreeOwner, hdiv, hopt, hp, hp', hown]
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hown
      have hp' : (nsTwinFin h).val % 2 = 0 := by
        rw [nsTwinFin_val]
        simp only [hp, ↓reduceIte]
        omega
      refine ⟨e, rfl, ?_, ?_⟩
      · simp [nsAdjOwner, hdiv, hopt, hp, hp']
      · simp [nsFreeOwner, hdiv, hopt, hp, hp', hown]
private theorem nsHeTo_of_adjOwner {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) {u : Fin n} {h : Fin (2 * mCap)}
    (hown : nsAdjOwner handles h = some u) :
    ∃ (e : UndirectedEdge n) (w : Fin n), handles ⟨h.val / 2, by omega⟩ = some e ∧
    w = (if h.val % 2 = 0 then e.hi else e.lo) ∧ w ≠ u ∧ nsHeToOf n mCap base x h = w.val ∧
    nsAdjOwner handles (nsTwinFin h) = some w ∧
    nsFreeOwner handles vfree (nsTwinFin h) = (if vfree u then some w else none) := by
  obtain ⟨e, hopt, htw, hfr⟩ := nsFreeOwner_adj_twin (vfree := vfree) hown
  obtain ⟨h0, h1⟩ := hG.heTo_eq ⟨h.val / 2, by omega⟩ e hopt
  refine ⟨e, if h.val % 2 = 0 then e.hi else e.lo, hopt, rfl, ?_, ?_, htw, hfr⟩
  · simp only [nsAdjOwner, hopt] at hown
    by_cases hp : h.val % 2 = 0
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hown ⊢
      rw [← hown]
      exact ne_of_gt e.lt
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hown ⊢
      rw [← hown]
      exact ne_of_lt e.lt
  · by_cases hp : h.val % 2 = 0
    · simp only [hp, ↓reduceIte]
      have hh : h = ⟨2 * (h.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hh]
      exact h0
    · simp only [hp, ↓reduceIte]
      have hh : h = ⟨2 * (h.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hh]
      exact h1
private theorem nsDllInv_if {n mCap base : ℕ} (isFree : Bool) {x : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : if isFree then
        DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
          (nsFreeNextOf n mCap base x) owner lists
      else
        DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
          (nsAdjNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap)
      (fun v => x.mem ((if isFree then base + 3 * n else base + 2 * n) + v.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
        h.val))
      (fun h => x.mem ((if isFree then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
        h.val))
      owner lists := by
  unfold nsFreeHeadOf nsFreePrevOf nsFreeNextOf nsAdjHeadOf nsAdjPrevOf nsAdjNextOf at h
  cases isFree <;> simpa only [Bool.false_eq_true, ↓reduceIte] using h

private theorem nsGraphInv_of_free_update {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vf' : Fin n → Bool} {x z : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (hmc : z.regs nsMCur = x.regs nsMCur)
    (hzm : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z.mem a = x.mem a)
    (hvf : ∀ v : Fin n, nsVFreeOf n base z v = if vf' v then 0 else 1)
    (hfl : ∃ fl, DLLInv n (2 * mCap) (nsFreeHeadOf n base z) (nsFreePrevOf n mCap base z)
      (nsFreeNextOf n mCap base z) (nsFreeOwner handles vf') fl) :
    NSGraphInv n mCap base handles vf' z := by
  obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
  have hmc_le := nsGraphInv_mCur_le hG
  have hact : ∀ i < x.regs nsMCur, nsActOf n base z i = nsActOf n base x i := fun i hi =>
    hzm _ (Or.inr (Or.inl (by omega)))
  have hpos : nsPosOf n mCap base z = nsPosOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))
  have hto : nsHeToOf n mCap base z = nsHeToOf n mCap base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))
  have hdeg' : nsDegOf n base z = nsDegOf n base x :=
    memSlice_eq fun a h1 h2 => hzm a (Or.inl (by omega))
  exact ⟨hG.handles_inj, hmc.trans hG.mCur_eq,
    fun i hi => by
      rw [hmc] at hi
      rw [hact i hi]
      exact hG.act_lt i hi,
    fun i hi => by
      have hi' : i < x.regs nsMCur := hmc ▸ hi
      simpa only [hact i hi', hpos] using hG.act_mem i hi',
    fun eid he => by
      have hpm := hG.pos_mem eid he
      refine ⟨?_, ?_⟩
      · rw [hmc, hpos]
        exact hpm.left
      · rw [hpos, hact _ hpm.left]
        exact hpm.right,
    fun eid e he => by
      rw [hto]
      exact hG.heTo_eq eid e he,
    hvf, ⟨adjLists, DLLInv.of_mem_eq (fun a h1 h2 => hzm a (Or.inl (by omega)))
        (fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega))))
        (fun a h1 h2 => hzm a (Or.inr (Or.inl (by omega)))) hAdjDll,
      fun v => by
        rw [hdeg']
        exact hDeg v⟩, hfl⟩

private def nsFreeToggleOwnStep {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vfree : Fin n → Bool) (u : Fin n) (addFree : Bool) (rem : List (Fin (2 * mCap)))
    (h : Fin (2 * mCap)) : Option (Fin n) :=
  if nsTwinFin h ∈ rem then nsFreeOwner handles vfree h
  else nsFreeOwner handles (Function.update vfree u addFree) h

private theorem nsFreeToggleOwnStep_init {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS} {u : Fin n} (addFree : Bool)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists) :
    nsFreeToggleOwnStep handles vfree u addFree (adjLists u) = nsFreeOwner handles vfree := by
  funext h
  by_cases hm : nsTwinFin h ∈ adjLists u
  · simp only [nsFreeToggleOwnStep, hm, ↓reduceIte]
  · simp only [nsFreeToggleOwnStep, hm, ↓reduceIte]
    have hne_u : ∀ (e : UndirectedEdge n), handles ⟨h.val / 2, by omega⟩ = some e →
        (h.val % 2 = 0 → e.hi ≠ u) ∧ (h.val % 2 ≠ 0 → e.lo ≠ u) := fun e ho => by
      have hdiv : (⟨(nsTwinFin h).val / 2, by omega⟩ : Fin mCap) = ⟨h.val / 2, by omega⟩ :=
        Fin.ext (nsAdjOwner_twin_div h)
      constructor
      · intro hp heq
        apply hm
        apply (hAdjDll.mem_iff u (nsTwinFin h)).mpr
        have hp' : (nsTwinFin h).val % 2 ≠ 0 := by
          rw [nsTwinFin_val]
          simp only [hp, ↓reduceIte]
          omega
        simp [nsAdjOwner, hdiv, ho, hp', heq]
      · intro hp heq
        apply hm
        apply (hAdjDll.mem_iff u (nsTwinFin h)).mpr
        have hp' : (nsTwinFin h).val % 2 = 0 := by
          rw [nsTwinFin_val]
          simp only [hp, ↓reduceIte]
          omega
        simp [nsAdjOwner, hdiv, ho, hp', heq]
    simp only [nsFreeOwner]
    cases ho : handles ⟨h.val / 2, by omega⟩ with
    | none => rfl
    | some e =>
      obtain ⟨h1, h2⟩ := hne_u e ho
      by_cases hp : h.val % 2 = 0
      · simp [hp, Function.update_of_ne (h1 hp)]
      · simp [hp, Function.update_of_ne (h2 hp)]

private theorem nsFreeToggleOwnStep_cons {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u w₀ : Fin n} (addFree : Bool) {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {e₀ : UndirectedEdge n} (hne_r : h₀ ∉ rest) (hown0 : nsAdjOwner handles h₀ = some u)
    (hopt0 : handles ⟨h₀.val / 2, by omega⟩ = some e₀)
    (hw0_def : w₀ = if h₀.val % 2 = 0 then e₀.hi else e₀.lo) :
    Function.update (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest)) (nsTwinFin h₀)
      (if addFree then some w₀ else none) =
      nsFreeToggleOwnStep handles vfree u addFree rest := by
  funext h
  by_cases hh : h = nsTwinFin h₀
  · subst hh
    simp only [Function.update_self, nsFreeToggleOwnStep, nsTwinFin_invol, hne_r, ↓reduceIte]
    obtain ⟨e', ho', _, hfe'⟩ :=
      nsFreeOwner_adj_twin (vfree := Function.update vfree u addFree) hown0
    rw [hopt0, Option.some.injEq] at ho'
    subst ho'
    simpa [hw0_def] using hfe'.symm
  · have hne' : nsTwinFin h ≠ h₀ := fun e => hh (by rw [← e, nsTwinFin_invol])
    simp only [Function.update_of_ne hh, nsFreeToggleOwnStep, List.mem_cons, hne', false_or]

private structure NSFreeToggleInv (n mCap w base : ℕ) (addFree : Bool)
    (handles : Fin mCap → Option (UndirectedEdge n)) (vfree : Fin n → Bool) (u : Fin n)
    (x : Data rNS) (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  regs : ∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 → z.regs i = x.regs i
  mem : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → z.mem a = x.mem a
  vfree_eq : ∀ v : Fin n, nsVFreeOf n base z v = if Function.update vfree u addFree v then 0 else 1
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT2) rem
  own : ∀ h ∈ rem, nsAdjOwner handles h = some u
  dll : ∃ fl, DLLInv n (2 * mCap) (nsFreeHeadOf n base z) (nsFreePrevOf n mCap base z)
    (nsFreeNextOf n mCap base z) (nsFreeToggleOwnStep handles vfree u addFree rem) fl

private theorem nsFreeToggle_keep_ne (i r : Fin rNS)
    (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1) (hr : 34 ≤ r.val) : i ≠ r := fun heq => by
  subst heq
  rcases hi with hi | rfl | rfl
  · omega
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

private theorem nsFreeToggle_keep2_ne (i r : Fin rNS)
    (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2) (hr : 37 ≤ r.val) : i ≠ r := fun heq => by
  subst heq
  rcases hi with hi | rfl | rfl | rfl
  · omega
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)

private theorem nsFreeToggle_mid_step {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u w₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {fl : Fin n → List (Fin (2 * mCap))} {z₁ : Data rNS}
    (hvu : vfree u = !addFree) (hfr0 : nsFreeOwner handles vfree (nsTwinFin h₀) =
      if vfree u then some w₀ else none)
    (hstep_own : Function.update (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest))
      (nsTwinFin h₀) (if addFree then some w₀ else none) =
      nsFreeToggleOwnStep handles vfree u addFree rest)
    (hz₁_b : z₁.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (hz₁_t3 : z₁.regs nsT3 = w₀.val) (hz₁_t4 : z₁.regs nsT4 = (nsTwinFin h₀).val)
    (hdll1 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₁) (nsFreePrevOf n mCap base z₁)
      (nsFreeNextOf n mCap base z₁)
      (nsFreeToggleOwnStep handles vfree u addFree (h₀ :: rest)) fl) :
    ∃ z₂ fl₂,
      ExecWithin w (if addFree then nsDllPushCode true else nsDllPopCode true) z₁ z₂ 15 ∧
      z₂.Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2 → z₂.regs i = z₁.regs i) ∧
      (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → z₂.mem a = z₁.mem a) ∧
      DLLInv n (2 * mCap) (nsFreeHeadOf n base z₂) (nsFreePrevOf n mCap base z₂)
        (nsFreeNextOf n mCap base z₂) (nsFreeToggleOwnStep handles vfree u addFree rest) fl₂ := by
  have hdll1' := nsDllInv_if true (x := z₁) (by simpa only [↓reduceIte] using hdll1)
  cases addFree with
  | true =>
    have hfresh : nsFreeToggleOwnStep handles vfree u true (h₀ :: rest) (nsTwinFin h₀) = none := by
      simp only [nsFreeToggleOwnStep, nsTwinFin_invol, List.mem_cons, true_or, ↓reduceIte, hfr0,
        hvu]
      rfl
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_m, h2_dll⟩ :=
      nsDllPushCode_exec true hSpace hVal (v₀ := w₀) (h₀ := nsTwinFin h₀) hz₁_b hbr1
        hz₁_t3 hz₁_t4 hdll1' hfresh
    refine ⟨z₂, Function.update fl w₀ (nsTwinFin h₀ :: fl w₀), h2_ex.mono (by omega), h2_b,
      fun i hi => h2_r i (nsFreeToggle_keep2_ne i nsT6 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT7 hi (by decide)),
      by simpa using h2_m, ?_⟩
    simp only [↓reduceIte] at hstep_own
    rw [← hstep_own]
    exact h2_dll
  | false =>
    have hmem_f :
        nsFreeToggleOwnStep handles vfree u false (h₀ :: rest) (nsTwinFin h₀) = some w₀ := by
      simp only [nsFreeToggleOwnStep, nsTwinFin_invol, List.mem_cons, true_or, ↓reduceIte, hfr0,
        hvu]
      rfl
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_m, h2_dll⟩ :=
      nsDllPopCode_exec true hSpace (v₀ := w₀) (h₀ := nsTwinFin h₀) hz₁_b hbr1
        hz₁_t3 hz₁_t4 hdll1' hmem_f
    refine ⟨z₂, Function.update fl w₀ ((fl w₀).erase (nsTwinFin h₀)), h2_ex, h2_b,
      fun i hi => h2_r i (nsFreeToggle_keep2_ne i nsT5 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT6 hi (by decide))
        (nsFreeToggle_keep2_ne i nsT7 hi (by decide)),
      by simpa using h2_m, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep_own
    rw [← hstep_own]
    exact h2_dll

private theorem nsFreeToggleBody_step {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x z : Data rNS} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    (hbr : NSBaseRegs n mCap base x) (hG : NSGraphInv n mCap base handles vfree x)
    (hvu : vfree u = !addFree)
    (hI : NSFreeToggleInv n mCap w base addFree handles vfree u x (h₀ :: rest) z) :
    ∃ z₃, ExecWithin w (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) z z₃ 24 ∧
      NSFreeToggleInv n mCap w base addFree handles vfree u x rest z₃ := by
  obtain ⟨fl, hDll_z⟩ := hI.dll
  have hbrz : NSBaseRegs n mCap base z :=
    nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
  obtain ⟨ht2_eq, hne_r, hind_r⟩ := hI.ind.cons_inv
  have hh0_lt := h₀.isLt
  have hown0 : nsAdjOwner handles h₀ = some u := hI.own h₀ (List.mem_cons_self ..)
  obtain ⟨e₀, w₀, hopt0, hw0_def, _, hto0, _, hfr0⟩ := nsHeTo_of_adjOwner hG hown0
  have hw0_lt := w₀.isLt
  have hto_z : z.mem (base + 5 * n + 2 * mCap + h₀.val) = w₀.val :=
    (hI.mem _ (Or.inr (Or.inl (by omega)))).trans hto0
  have hstep_own := nsFreeToggleOwnStep_cons (vfree := vfree) addFree hne_r hown0 hopt0 hw0_def
  suffices hwp : WP w (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) z fun z₃ t =>
      t ≤ 24 ∧ NSFreeToggleInv n mCap w base addFree handles vfree u x rest z₃ by
    obtain ⟨z₃, t, he, ht, hI₃⟩ := hwp
    exact ⟨z₃, he.mono ht, hI₃⟩
  refine WP.bounded hI.bnd ?_
  have hbody_eq : (if addFree then nsMarkFreeBody else nsMarkNotFreeBody) =
      ram_exact[ nsT2 ← nsT2 - nsOneP; nsT6 ← nsHeToBase + nsT2; nsT3 ← *nsT6;
        ⟪nsTwinCode nsT2 nsT4⟫;
        ⟪if addFree then nsDllPushCode true else nsDllPopCode true⟫;
        nsT6 ← nsAdjNextBase + nsT2; nsT2 ← *nsT6 ] := by
    cases addFree <;> rfl
  rw [hbody_eq]
  by_cases hp : h₀.val % 2 = 0 <;>
  · wram_exec [nsTwinCode, hbrz.regs_oneP, hbrz.regs_twoP, hbrz.regs_zeroP,
      hbrz.regs_heToBase, ht2_eq, hto_z, hp]
    · refine WP.name fun z₁ hz₁ => ?_
      have hbz₁ : z₁.Bounded w := by
        subst hz₁
        have := hI.bnd
        wram_bounded
        all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
      have hz₁_r (i : Fin rNS) (hi : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1) :
          z₁.regs i = z.regs i := by
        subst hz₁
        simp only [Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT4 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT7 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT3 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide)),
          Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide))]
      have hbr1 : NSBaseRegs n mCap base z₁ :=
        nsBaseRegs_of_eq hbrz (fun i hi => hz₁_r i (Or.inl (by omega)))
      have hz₁_m : z₁.mem = z.mem := by
        rw [hz₁]
        wram_simp
      have hz₁_t3 : z₁.regs nsT3 = w₀.val := hz₁.symm ▸ by wram_simp
      have hz₁_t4 : z₁.regs nsT4 = (nsTwinFin h₀).val :=
        hz₁.symm ▸ by wram_simp [nsTwinFin_val, hp]
      have hz₁_t2 : z₁.regs nsT2 = h₀.val := hz₁.symm ▸ by wram_simp
      obtain ⟨z₂, fl₂, hz₂_ex, hz₂_b, hz₂_r, hz₂_m, hz₂_dll⟩ :=
        nsFreeToggle_mid_step addFree hSpace hVal hvu hfr0 hstep_own hbz₁ hbr1 hz₁_t3 hz₁_t4
          (DLLInv.of_mem_eq (fun _ _ _ => congrFun hz₁_m _) (fun _ _ _ => congrFun hz₁_m _)
            (fun _ _ _ => congrFun hz₁_m _) hDll_z)
      have hbr2 : NSBaseRegs n mCap base z₂ :=
        nsBaseRegs_of_eq hbr1 (fun i hi => hz₂_r i (Or.inl (by omega)))
      have hnxt_z2 : z₂.mem (base + 5 * n + 6 * mCap + h₀.val) = nsAdjNextOf n mCap base x h₀ :=
        (hz₂_m _ (Or.inr (Or.inl (by omega)))).trans
          ((congrFun hz₁_m _).trans (hI.mem _ (Or.inr (Or.inl (by omega)))))
      refine WP.of_execWithin hz₂_ex ?_
      wram_exec [hbr2.regs_adjNextBase,
        (hz₂_r nsT2 (Or.inr (Or.inr (Or.inr rfl)))).trans hz₁_t2, hnxt_z2]
      · intro hby
        refine ⟨by omega, hby, fun i hi => by
            have hi2 : i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 ∨ i = nsT2 := by
              rcases hi with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
            rw [Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide)),
              Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide)),
              hz₂_r i hi2, hz₁_r i hi, hI.regs i hi],
          fun a ha =>
            (hz₂_m a (by rcases ha with ha | ⟨h1, h2⟩ | ha <;> omega)).trans
              ((congrFun hz₁_m a).trans (hI.mem a ha)),
          fun v =>
            (hz₂_m _ (Or.inr (Or.inl (by have := v.isLt; omega)))).trans
              ((congrFun hz₁_m _).trans (hI.vfree_eq v)),
          by
            wram_simp
            exact hind_r,
          fun h hh => hI.own h (List.mem_cons_of_mem h₀ hh), ⟨fl₂, hz₂_dll⟩⟩

private theorem nsFreeToggle_loop_exec {n mCap w base : ℕ} (addFree : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x : Data rNS}
    (hbr : NSBaseRegs n mCap base x) (hG : NSGraphInv n mCap base handles vfree x)
    (hvu : vfree u = !addFree) (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hI : NSFreeToggleInv n mCap w base addFree handles vfree u x rem z) :
    ∃ y, ExecWithin w (.loop (.lt nsZeroP nsT2)
        (if addFree then nsMarkFreeBody else nsMarkNotFreeBody)) z y (27 * rem.length + 2) ∧
      NSFreeToggleInv n mCap w base addFree handles vfree u x [] y := by
  induction rem generalizing z with
  | nil =>
    have ht20 : z.regs nsT2 = 0 := by
      have hind := hI.ind
      generalize h : z.regs nsT2 = t at hind
      cases hind
      rfl
    have hbrz : NSBaseRegs n mCap base z :=
      nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
    exact ⟨z, .loop_exit (by simp [Cond.holds_lt, hbrz.regs_zeroP, ht20]), hI⟩
  | cons h₀ rest ih =>
    have hbrz : NSBaseRegs n mCap base z :=
      nsBaseRegs_of_eq hbr (fun i hi => hI.regs i (Or.inl (by omega)))
    obtain ⟨ht2_eq, _, _⟩ := hI.ind.cons_inv
    obtain ⟨z₃, hbody_ex, hI₃⟩ := nsFreeToggleBody_step addFree hSpace hVal hbr hG hvu hI
    obtain ⟨y, hy_ex, hIy⟩ := ih z₃ hI₃
    have hcond : (Cond.lt nsZeroP nsT2).Holds z := by
      simp [Cond.holds_lt, hbrz.regs_zeroP, ht2_eq]
    exact ⟨y, (ExecWithin.loop_iter hcond hbody_ex hy_ex).mono (by simp; omega), hIy⟩

private theorem nsFreeToggle_exec {n mCap w base : ℕ} (addFree : Bool) (rU : Fin rNS)
    (hrU : rU = nsT0 ∨ rU = nsT1)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x) (hru : x.regs rU = u.val)
    (hG : NSGraphInv n mCap base handles vfree x) (hvu : vfree u = !addFree) :
    ∃ y, ExecWithin w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) x y
    (27 * nsDegOf n base x u + 7) ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 31 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
    (∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
    NSGraphInv n mCap base handles (Function.update vfree u addFree) y := by
  obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
  obtain ⟨freeLists, hFreeDll⟩ := hG.free_dll
  have hu_lt := u.isLt
  have hown_init := nsFreeToggleOwnStep_init (vfree := vfree) (u := u) addFree hAdjDll
  have hwp_all : WP w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) x fun y t =>
      t ≤ 27 * nsDegOf n base x u + 7 ∧
        NSFreeToggleInv n mCap w base addFree handles vfree u x [] y := by
    refine WP.bounded hb ?_
    have hcode_eq : (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) =
        (if addFree then
          ram_exact[ nsT6 ← nsVFreeBase + rU; *nsT6 ← nsZeroP; nsT6 ← nsAdjHeadBase +
            rU; nsT2 ← *nsT6;
            while nsZeroP < nsT2 do [ ⟪nsMarkFreeBody⟫ ] ]
        else
          ram_exact[ nsT6 ← nsVFreeBase + rU; *nsT6 ← nsOneP; nsT6 ← nsAdjHeadBase +
            rU; nsT2 ← *nsT6;
            while nsZeroP < nsT2 do [ ⟪nsMarkNotFreeBody⟫ ] ]) := by
      cases addFree <;> rfl
    rw [hcode_eq]
    rcases hrU with rfl | rfl <;> cases addFree <;>
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wram_exec [hbr.regs_vFreeBase, hbr.regs_adjHeadBase, hbr.regs_zeroP, hbr.regs_oneP, hru]
      · refine WP.name fun z₀ hz₀ => ?_
        have hbz0 : z₀.Bounded w := by
          subst hz₀
          wram_bounded
          all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
        obtain ⟨y, hy_ex, hIy⟩ :=
          nsFreeToggle_loop_exec _ hSpace hVal hbr hG hvu (adjLists u) z₀ (by
            subst hz₀
            exact ⟨hbz0, fun i hi => by
                simp only [Data.write_regs,
                  Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT2 hi (by decide)),
                  Data.set_regs_of_ne (nsFreeToggle_keep_ne i nsT6 hi (by decide))],
              fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
              fun v => by
                by_cases hv : v = u
                · subst hv
                  simp [nsVFreeOf, Data.set_mem, Data.write_mem]
                · have := Fin.val_ne_of_ne hv
                  simp only [nsVFreeOf, Function.update_of_ne hv]
                  exact (by wram_simp : _ = x.mem (base + 4 * n + v.val)).trans (hG.vfree_eq v),
              by
                wram_simp
                exact hAdjDll.ind u,
              fun h hh => (hAdjDll.mem_iff u h).mp hh,
              ⟨freeLists, hown_init.symm ▸ DLLInv.of_mem_eq (fun a h1 h2 => by wram_simp)
                (fun a h1 h2 => by wram_simp) (fun a h1 h2 => by wram_simp) hFreeDll⟩⟩)
        have hdu := hDeg u
        exact WP.of_execWithin hy_ex (fun _ => ⟨by omega, hIy⟩)
  obtain ⟨y, t, hy_ex, ht, hIy⟩ := hwp_all
  obtain ⟨fl, hyDll⟩ := hIy.dll
  have hown_end : nsFreeToggleOwnStep handles vfree u addFree [] =
      nsFreeOwner handles (Function.update vfree u addFree) := by
    funext h
    simp [nsFreeToggleOwnStep]
  exact ⟨y, hy_ex.mono ht, hIy.bnd, hIy.regs, hIy.mem,
    nsGraphInv_of_free_update hG (hIy.regs nsMCur (Or.inl (by decide))) hIy.mem hIy.vfree_eq
      ⟨fl, hown_end ▸ hyDll⟩⟩

private theorem nsReg_ne {i r : Fin rNS} {k : ℕ} (hi : i.val ≤ k) (hr : k < r.val) : i ≠ r :=
  fun h => absurd (h ▸ hi) (Nat.not_le.mpr hr)

private theorem nsUpdate_false_true {n : ℕ} {vfree : Fin n → Bool} {u f : Fin n}
    (hf : Function.update vfree u false f = true) : vfree f = true ∧ f ≠ u := by
  by_cases h : f = u
  · subst h
    simp at hf
  · simp only [Function.update_of_ne h] at hf
    exact ⟨hf, h⟩
private theorem nsSqrtKeep_ne (i r : Fin rNS)
    (hi : i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2)
    (hr : r = nsMEpoch ∨ r = nsDelta ∨ r = nsT0 ∨ r = nsT1 ∨ r = nsT2) : i ≠ r := by
  intro heq
  subst heq
  rcases hi with h | rfl | rfl | rfl | rfl <;>
    rcases hr with hr | hr | hr | hr | hr <;>
    first | (rw [hr] at h; exact absurd h (by decide)) | exact absurd hr (by decide)

private theorem nsSqrtLoop_exec {n mCap w base : ℕ} (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (hbr : NSBaseRegs n mCap base x) (hmc_le : x.regs nsMCur ≤ mCap)
    (d : ℕ) (z : Data rNS) (hdS : d ≤ Nat.sqrt (2 * x.regs nsMCur)) (hzb : z.Bounded w)
    (hzm : z.mem = x.mem)
    (hzreg : ∀ i : Fin rNS,
      i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → z.regs i = x.regs i)
    (hme : z.regs nsMEpoch = x.regs nsMCur) (ht0 : z.regs nsT0 = 2 * x.regs nsMCur + 1)
    (ht1 : z.regs nsT1 = d) (ht2 : z.regs nsT2 = (d + 1) * (d + 1)) :
    ∃ y, ExecWithin w (.loop (.lt nsT2 nsT0) (ram_exact[
      nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsOneP]))
      z y (6 * (Nat.sqrt (2 * x.regs nsMCur) - d) + 2) ∧
      y.Bounded w ∧ y.mem = x.mem ∧
      (∀ i : Fin rNS,
        i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) ∧
      y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsT1 = Nat.sqrt (2 * x.regs nsMCur) := by
  let S := Nat.sqrt (2 * x.regs nsMCur)
  have hS_sq : S * S ≤ 2 * x.regs nsMCur := Nat.sqrt_le (2 * x.regs nsMCur)
  have hS_lt : 2 * x.regs nsMCur < (S + 1) * (S + 1) := Nat.lt_succ_sqrt (2 * x.regs nsMCur)
  induction hr : S - d generalizing d z with
  | zero =>
    have hdS_eq : d = S := by omega
    subst hdS_eq
    exact ⟨z, .loop_exit (by simp [Cond.holds_lt, ht0, ht2]; omega), hzb, hzm, hzreg, hme, ht1⟩
  | succ k ih =>
    have hlt : d < S := by omega
    have hsq_le : (d + 1) * (d + 1) ≤ 2 * x.regs nsMCur :=
      (Nat.mul_le_mul (by omega : d + 1 ≤ S) (by omega : d + 1 ≤ S)).trans hS_sq
    have hS_le : S ≤ x.regs nsMCur + 1 := by
      by_contra h
      have h1 : x.regs nsMCur + 2 ≤ S := by omega
      have h2 := (Nat.mul_le_mul h1 h1).trans hS_sq
      nlinarith
    have hbrz : NSBaseRegs n mCap base z :=
      nsBaseRegs_of_eq hbr (fun i hi => hzreg i (Or.inl (by omega)))
    have hstep : ∃ z₁, ExecWithin w (ram_exact[
        nsT1 ← nsT1 + nsOneP; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsT1; nsT2 ← nsT2 + nsOneP])
        z z₁ 4 ∧ z₁.Bounded w ∧ z₁.mem = x.mem ∧
        (∀ i : Fin rNS,
          i.val ≤ 19 ∨ i = nsMatchCnt ∨ i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 →
            z₁.regs i = x.regs i) ∧
        z₁.regs nsMEpoch = x.regs nsMCur ∧ z₁.regs nsT0 = 2 * x.regs nsMCur + 1 ∧
        z₁.regs nsT1 = d + 1 ∧ z₁.regs nsT2 = (d + 2) * (d + 2) := by
      refine WP.exists_execWithin (WP.bounded hzb ?_)
      wram_exec [hbrz.regs_oneP, ht1, ht2]
      · intro hby
        refine ⟨le_rfl, hby, hzm, fun i hi => by
            rw [Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
              Data.set_regs_of_ne (nsSqrtKeep_ne i nsT1 hi (by simp)), hzreg i hi],
          by wram_simp [hme], by wram_simp [ht0], by wram_simp, by wram_simp; ring⟩
    obtain ⟨z₁, hs_ex, hzb1, hzm1, hzreg1, hme1, ht01, ht11, ht21⟩ := hstep
    obtain ⟨y, hy_ex, rest⟩ :=
      ih (d + 1) z₁ (by omega) hzb1 hzm1 hzreg1 hme1 ht01 ht11 ht21 (by omega)
    have hcond : (Cond.lt nsT2 nsT0).Holds z := by
      simp [Cond.holds_lt, ht0, ht2]
      omega
    exact ⟨y, (ExecWithin.loop_iter hcond hs_ex hy_ex).mono (by omega), rest⟩

private theorem nsRecomputeDeltaCode_exec {n mCap w base : ℕ}
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x) (hmc_le : x.regs nsMCur ≤ mCap) :
    ∃ y, ExecWithin w nsRecomputeDeltaCode x y (7 * Nat.sqrt (2 * x.regs nsMCur) + 10) ∧
    y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
    y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1 ∧
    (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) := by
  let S := Nat.sqrt (2 * x.regs nsMCur)
  have hS_le : S ≤ x.regs nsMCur + 1 := by
    by_contra h
    have h1 : x.regs nsMCur + 2 ≤ S := by omega
    have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * x.regs nsMCur))
    nlinarith
  suffices hwp : WP w nsRecomputeDeltaCode x fun y t =>
      t ≤ 7 * S + 10 ∧ y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
      y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
      y.regs nsMEpoch = x.regs nsMCur ∧ y.regs nsDelta = S + 1 ∧
      (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) by
    obtain ⟨y, t, he, ht, rest⟩ := hwp
    exact ⟨y, he.mono ht, rest⟩
  refine WP.bounded hb ?_
  wram_exec [nsRecomputeDeltaCode, hbr.regs_zeroP, hbr.regs_oneP]
  · refine WP.name fun z₀ hz₀ => ?_
    have hbz0 : z₀.Bounded w := by
      subst hz₀
      wram_bounded
      all_goals exact hVal.of_le (by omega)
    obtain ⟨z₁, hl_ex, hbz1, hzm1, hzr1, hme1, ht11⟩ :=
      nsSqrtLoop_exec hVal hbr hmc_le 0 z₀ (Nat.zero_le S) hbz0 (by subst hz₀; rfl)
        (fun i hi => by
          subst hz₀
          simp only [Data.set_regs_of_ne (nsSqrtKeep_ne i nsT2 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsT1 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsT0 hi (by simp)),
            Data.set_regs_of_ne (nsSqrtKeep_ne i nsMEpoch hi (by simp))])
        (by subst hz₀; wram_simp) (by subst hz₀; wram_simp; omega)
        (by subst hz₀; wram_simp) (by subst hz₀; wram_simp)
    refine WP.of_execWithin hl_ex ?_
    have hbr1 : NSBaseRegs n mCap base z₁ :=
      nsBaseRegs_of_eq hbr (fun i hi => hzr1 i (Or.inl (by omega)))
    wram_exec [hbr1.regs_oneP, ht11]
    · intro hby
      refine ⟨by omega, hby, hzm1,
        nsBaseRegs_of_eq hbr1 (fun i hi =>
          Data.set_regs_of_ne (nsSqrtKeep_ne i nsDelta (Or.inl (by omega)) (by simp)) _),
        by wram_simp [hzr1 nsMCur (Or.inl (by decide))],
        (Data.set_regs_of_ne (by decide : nsMatchCnt ≠ nsDelta) _).trans
          (hzr1 nsMatchCnt (Or.inr (Or.inl rfl))),
        by wram_simp [hme1], Data.set_regs_self _ _ _,
        fun i hi => by
          rw [Data.set_regs_of_ne
            (nsSqrtKeep_ne i nsDelta (by rcases hi with h | h | h <;> simp [h]) (by simp)),
            hzr1 i (by rcases hi with h | h | h <;> simp [h])]⟩
private theorem nsUpdateEpochGrowCode_exec {n mCap w base : ℕ}
    (hVal : Fits w (4 * n + 4 * mCap + 32)) {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hmc_le : x.regs nsMCur ≤ mCap) (hdelta : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle2 : x.regs nsMEpoch ≤ 2 * x.regs nsMCur) (hinc : x.regs nsMCur ≤ 2 * x.regs nsMEpoch + 1) :
    ∃ y, ExecWithin w nsUpdateEpochGrowCode x y (7 * Nat.sqrt (2 * x.regs nsMCur) + 14) ∧
    y.Bounded w ∧ y.mem = x.mem ∧ NSBaseRegs n mCap base y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
    y.regs nsDelta = Nat.sqrt (2 * y.regs nsMEpoch) + 1 ∧ x.regs nsDelta ≤ y.regs nsDelta ∧
    y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧ y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
    neimanSolomonPotential y ≤ neimanSolomonPotential x ∧
    (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) := by
  have hme_le : x.regs nsMEpoch ≤ 2 * mCap := by omega
  suffices hwp : WP w nsUpdateEpochGrowCode x fun y t =>
      t ≤ 7 * Nat.sqrt (2 * x.regs nsMCur) + 14 ∧ y.Bounded w ∧ y.mem = x.mem ∧
      NSBaseRegs n mCap base y ∧
      y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMatchCnt = x.regs nsMatchCnt ∧
      y.regs nsDelta = Nat.sqrt (2 * y.regs nsMEpoch) + 1 ∧ x.regs nsDelta ≤ y.regs nsDelta ∧
      y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧ y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
      neimanSolomonPotential y ≤ neimanSolomonPotential x ∧
      (∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i) by
    obtain ⟨y, t, he, ht, rest⟩ := hwp
    exact ⟨y, he.mono ht, rest⟩
  refine WP.bounded hb ?_
  by_cases hgt : x.regs nsMEpoch + x.regs nsMEpoch < x.regs nsMCur
  · wram_exec [nsUpdateEpochGrowCode, hgt]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        exact hVal.of_le (by omega)
      have hbr0 : NSBaseRegs n mCap base z₀ := nsBaseRegs_of_eq hbr
        (fun i hi => by
          subst hz₀
          exact Data.set_regs_of_ne (nsReg_ne hi (by decide)) _)
      have hmc0 : z₀.regs nsMCur = x.regs nsMCur := hz₀.symm ▸ by wram_simp
      have hmt0 : z₀.regs nsMatchCnt = x.regs nsMatchCnt := hz₀.symm ▸ by wram_simp
      have hm0 : z₀.mem = x.mem := by
        rw [hz₀]
        wram_simp
      obtain ⟨y, hy_ex, hyb, hym, hbry, hmc, hmt, hme, hdl, harg⟩ :=
        nsRecomputeDeltaCode_exec hVal hbz0 hbr0 (hmc0.symm ▸ hmc_le)
      have hmc' : y.regs nsMCur = x.regs nsMCur := hmc.trans hmc0
      have hme' : y.regs nsMEpoch = x.regs nsMCur := hme.trans hmc0
      have hdl' : y.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1 := hdl.trans (by rw [hmc0])
      refine WP.of_execWithin hy_ex fun _ => ⟨by omega, hyb, hym.trans hm0,
        hbry, hmc', hmt.trans hmt0, by rw [hdl', hme'],
        by
          rw [hdl', hdelta]
          exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 1,
        by omega, by omega, by simp [neimanSolomonPotential, hmc', hme'],
        fun i hi => (harg i hi).trans (hz₀.symm ▸ by rcases hi with rfl | rfl | rfl <;> wram_simp)⟩
  · wram_exec [nsUpdateEpochGrowCode, hbr.regs_zeroP, hgt]
    · intro hby
      refine ⟨by omega, hby, rfl,
        nsBaseRegs_of_eq hbr (fun i hi => by
          simp only [Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT6),
            Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT0)]),
        by wram_simp, by wram_simp, by wram_simp [hdelta],
        by
          wram_simp
          exact le_rfl,
        by
          wram_simp
          omega,
        by
          wram_simp
          omega,
        by
          simp only [neimanSolomonPotential]
          wram_simp
          exact le_rfl,
        fun i hi => by rcases hi with rfl | rfl | rfl <;> wram_simp⟩
private theorem nsAdjOwner_mkUnordered {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {h : Fin (2 * mCap)} {u w : Fin n}
    {e : UndirectedEdge n} (hopt : handles ⟨h.val / 2, by omega⟩ = some e)
    (hown : nsAdjOwner handles h = some u)
    (hw : w = if h.val % 2 = 0 then e.hi else e.lo) (hne : w ≠ u) :
    e = UndirectedEdge.mkUnordered w u hne := by
  simp only [nsAdjOwner, hopt] at hown
  by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte, Option.some.injEq] at hown hw
  · subst hw
    simp only [UndirectedEdge.mkUnordered, show ¬ e.hi < u from hown ▸ not_lt.mpr e.lt.le,
      ↓reduceDIte]
    cases e with
    | mk lo hi lt =>
      dsimp only at hown
      subst hown
      rfl
  · subst hw
    simp only [UndirectedEdge.mkUnordered, show e.lo < u from hown ▸ e.lt, ↓reduceDIte]
    cases e with
    | mk lo hi lt =>
      dsimp only at hown
      subst hown
      rfl
private theorem nsFreeHead_zero_iff {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (v : Fin n) : nsFreeHeadOf n base x v = 0 ↔
    ∀ (u : Fin n) (hne : u ≠ v), vfree u = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered u v hne) := by
  obtain ⟨fl, hDll⟩ := hG.free_dll
  constructor
  · intro h0 u hne hvf ⟨eid, heid⟩
    have hmem : ∃ h : Fin (2 * mCap), nsFreeOwner handles vfree h = some v := by
      simp only [UndirectedEdge.mkUnordered] at heid
      split_ifs at heid with hlt
      · refine ⟨⟨2 * eid.val + 1, by omega⟩, ?_⟩
        have hdiv : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid :=
          Fin.ext (by dsimp; omega)
        simp [nsFreeOwner, hdiv, heid, hvf]
      · refine ⟨⟨2 * eid.val, by omega⟩, ?_⟩
        have hp : (2 * eid.val) % 2 = 0 := by omega
        simp [nsFreeOwner, heid, hp, hvf]
    obtain ⟨h, hh⟩ := hmem
    have hin : h ∈ fl v := (hDll.mem_iff v h).mpr hh
    have hind := hDll.ind v
    rw [h0] at hind
    generalize hfl : fl v = L at hind hin
    cases hind
    cases hin
  · intro hno
    by_contra hne0
    have hind := hDll.ind v
    generalize hhv : nsFreeHeadOf n base x v = hv at hind
    generalize hfl : fl v = L at hind
    cases hind with
    | nil => exact hne0 hhv
    | @cons h _ _ _ =>
      have hown : nsFreeOwner handles vfree h = some v := (hDll.mem_iff v h).mp (by rw [hfl]; simp)
      simp only [nsFreeOwner] at hown
      cases ho : handles ⟨h.val / 2, by omega⟩ with
      | none => simp [ho] at hown
      | some e =>
        rw [ho] at hown
        let w := if h.val % 2 = 0 then e.hi else e.lo
        have hown' : (if vfree w then some (if h.val % 2 = 0 then e.lo else e.hi) else none) =
            some v := by
          by_cases hp : h.val % 2 = 0 <;>
            simp only [w, hp, ↓reduceIte] at hown ⊢ <;> exact hown
        cases hvf : vfree w with
        | false => simp [hvf] at hown'
        | true =>
          simp only [hvf, ↓reduceIte, Option.some.injEq] at hown'
          have hne' : w ≠ v := by
            rw [← hown']
            by_cases hp : h.val % 2 = 0 <;> simp [w, hp, ne_of_gt e.lt, ne_of_lt e.lt]
          refine hno w hne' hvf ⟨⟨h.val / 2, by omega⟩, ?_⟩
          rw [ho]
          congr 1
          exact nsAdjOwner_mkUnordered ho (by
            by_cases hp : h.val % 2 = 0 <;>
              simp only [nsAdjOwner, ho, hp, ↓reduceIte] at hown' ⊢ <;> exact congrArg some hown')
            rfl hne'
private theorem nsFreeHead_pos_spec {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) {v : Fin n} (hpos : 0 < nsFreeHeadOf n base x v) :
    ∃ (h : Fin (2 * mCap)) (w : Fin n) (hne : w ≠ v), nsFreeHeadOf n base x v = h.val + 1 ∧
    nsHeToOf n mCap base x h = w.val ∧ vfree w = true ∧
    ∃ eid, handles eid = some (UndirectedEdge.mkUnordered w v hne) := by
  obtain ⟨fl, hDll⟩ := hG.free_dll
  have hind := hDll.ind v
  generalize hhv : nsFreeHeadOf n base x v = hv at hind
  generalize hfl : fl v = L at hind
  cases hind with
  | nil => omega
  | @cons h _ _ _ =>
    have hown : nsFreeOwner handles vfree h = some v := (hDll.mem_iff v h).mp (by rw [hfl]; simp)
    have hadj : nsAdjOwner handles h = some v := by
      simp only [nsFreeOwner] at hown
      simp only [nsAdjOwner]
      cases ho : handles ⟨h.val / 2, by omega⟩ with
      | none => simp [ho] at hown
      | some e =>
        simp only [ho] at hown ⊢
        by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte] at hown ⊢
        · split_ifs at hown
          exact hown
        · split_ifs at hown
          exact hown
    obtain ⟨e, w, hopt, hw_def, hw_ne, hto, _, _⟩ := nsHeTo_of_adjOwner hG hadj
    have hvf : vfree w = true := by
      simp only [nsFreeOwner, hopt] at hown
      by_cases hp : h.val % 2 = 0 <;> simp only [hp, ↓reduceIte] at hown hw_def
      · subst hw_def
        cases h1 : vfree e.hi <;> simp [h1] at hown ⊢
      · subst hw_def
        cases h1 : vfree e.lo <;> simp [h1] at hown ⊢
    refine ⟨h, w, hw_ne, rfl, hto, hvf, ⟨h.val / 2, by omega⟩, ?_⟩
    rw [hopt]
    congr 1
    exact nsAdjOwner_mkUnordered hopt hadj hw_def hw_ne
private def NSActiveInv (n mCap w base : ℕ) (handles : Fin mCap → Option (UndirectedEdge n))
    (mate : Fin n → Option (Fin n)) (vfree : Fin n → Bool) (pend : Finset (Fin n))
    (x : Data rNS) : Prop :=
  x.Bounded w ∧ NSBaseRegs n mCap base x ∧ x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1 ∧
  x.regs nsMCur ≤ 2 * x.regs nsMEpoch ∧ NSGraphInv n mCap base handles vfree x ∧
  NSMateInv n mCap base handles mate x ∧ (∀ v : Fin n, vfree v = true ↔ mate v = none ∧ v ∉ pend) ∧
  (∀ v ∈ pend, mate v = none) ∧ (∀ u v (hne : u ≠ v), vfree u = true → vfree v = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered u v hne)) ∧
  (∀ u v, mate u = some v → ∀ fu fv, fu ≠ fv → vfree fu = true → vfree fv = true →
    ∀ h1 : min fu u < max fu u, (∃ eid, handles eid = some ⟨min fu u, max fu u, h1⟩) →
    ∀ h2 : min fv v < max fv v, ¬∃ eid, handles eid = some ⟨min fv v, max fv v, h2⟩)
private theorem nsActiveInv_to_state {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x : Data rNS} (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hle2 : x.regs nsMEpoch ≤ 2 * x.regs nsMCur)
    (hdeg : ∀ u, mate u = none → nsDegOf n base x u ≤ 2 * x.regs nsDelta) :
    ∃ s : DynamicMatchingHandleState n mCap, s.handles = handles ∧ s.mate = mate ∧
    NSInv n mCap w base s x := by
  obtain ⟨hb, hbr, hdel, hle1, hG, hM, hvf, _, hlen1, hlen3⟩ := hA
  have hvfeq : vfree = fun u => (mate u).isNone := by
    funext u
    cases hm : mate u with
    | none => simp [Option.isNone, (hvf u).mpr ⟨hm, by simp⟩]
    | some _ =>
      cases hv : vfree u with
      | false => rfl
      | true =>
        have := ((hvf u).mp hv).left
        rw [hm] at this
        cases this
  let es : Finset (UndirectedEdge n) :=
    Finset.univ.biUnion fun eid : Fin mCap => (handles eid).toFinset
  have hmem_es : ∀ e, e ∈ es ↔ ∃ eid, handles eid = some e := fun e => by
    simp only [es, Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
  let s : DynamicMatchingHandleState n mCap :=
    { edgeSet := es, mate := mate, mate_symm := hM.mate_symm, mate_irrefl := hM.mate_irrefl
      mate_mem_edges := fun u v h huv => (hmem_es _).mpr (hM.mate_mem u v h huv)
      no_len1_aug := fun e he => by
        obtain ⟨eid, heid⟩ := (hmem_es e).mp he
        by_contra hnot
        simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hnot
        have h1 : vfree e.lo = true := (hvf e.lo).mpr ⟨hnot.left, by simp⟩
        have h2 : vfree e.hi = true := (hvf e.hi).mpr ⟨hnot.right, by simp⟩
        rcases e with ⟨lo, hi, hlt⟩
        refine hlen1 lo hi (ne_of_lt hlt) h1 h2 ⟨eid, ?_⟩
        simp only [UndirectedEdge.mkUnordered, hlt, ↓reduceDIte]
        exact heid
      no_len3_aug := fun u v huv fu fv hne hfu hfv h1 hm1 h2 hm2 => by
        rw [Option.isNone_iff_eq_none] at hfu hfv
        exact hlen3 u v huv fu fv hne ((hvf fu).mpr ⟨hfu, by simp⟩) ((hvf fv).mpr ⟨hfv, by simp⟩)
          h1 ((hmem_es _).mp hm1) h2 ((hmem_es _).mp hm2)
      handles := handles
      handles_inj := hG.handles_inj
      mem_edgeSet_iff := hmem_es }
  exact ⟨s, rfl, rfl, hb, hbr, hdel, hle1, hle2, hvfeq ▸ hG, hM, hdeg⟩
private structure NSFrame (n mCap base : ℕ) (x y : Data rNS) : Prop where
  mCur_eq : y.regs nsMCur = x.regs nsMCur
  mEpoch_eq : y.regs nsMEpoch = x.regs nsMEpoch
  delta_eq : y.regs nsDelta = x.regs nsDelta
  args_eq : ∀ i : Fin rNS, i = nsArg0 ∨ i = nsArg1 ∨ i = nsArg2 → y.regs i = x.regs i
  deg_eq : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v
  act_eq : ∀ a, base + 5 * n ≤ a → a < base + 5 * n + 4 * mCap → y.mem a = x.mem a
  mod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem
private theorem NSFrame.trans {n mCap base : ℕ} {x y z : Data rNS}
    (h1 : NSFrame n mCap base x y) (h2 : NSFrame n mCap base y z) : NSFrame n mCap base x z :=
  ⟨h2.mCur_eq.trans h1.mCur_eq, h2.mEpoch_eq.trans h1.mEpoch_eq, h2.delta_eq.trans h1.delta_eq,
   fun i hi => (h2.args_eq i hi).trans (h1.args_eq i hi),
   fun v => (h2.deg_eq v).trans (h1.deg_eq v),
   fun a ha1 ha2 => (h2.act_eq a ha1 ha2).trans (h1.act_eq a ha1 ha2),
   esModifies_trans h1.mod h2.mod⟩
private theorem NSFrame.of_reg_mem {n mCap base : ℕ} {x y : Data rNS}
    (hreg : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → y.regs i = x.regs i)
    (hdeg : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v)
    (hact : ∀ a, base + 5 * n ≤ a → a < base + 5 * n + 4 * mCap → y.mem a = x.mem a)
    (hmod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem) :
    NSFrame n mCap base x y :=
  ⟨hreg nsMCur (by decide) (by decide), hreg nsMEpoch (by decide) (by decide),
   hreg nsDelta (by decide) (by decide),
   fun i hi => by rcases hi with rfl | rfl | rfl <;> exact hreg _ (by decide) (by decide),
   hdeg, hact, hmod⟩
private theorem NSFrame.of_mem_eq {n mCap base : ℕ} {x y : Data rNS}
    (hreg : ∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) (hmem : y.mem = x.mem) :
    NSFrame n mCap base x y :=
  NSFrame.of_reg_mem (fun i hi _ => hreg i hi) (fun _ => congrFun hmem _)
    (fun a _ _ => congrFun hmem a) (by rw [hmem]; exact Modifies.refl _ _)
private theorem nsActiveInv_mk {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {pend : Finset (Fin n)} {x y : Data rNS}
    (hby : y.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hdel : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle1 : x.regs nsMCur ≤ 2 * x.regs nsMEpoch)
    (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y) (hMy : NSMateInv n mCap base handles mate y)
    (hvf : ∀ u : Fin n, vfree u = true ↔ mate u = none ∧ u ∉ pend)
    (hpm : ∀ u ∈ pend, mate u = none)
    (hlen1 : ∀ (a b : Fin n) (hab : a ≠ b), vfree a = true → vfree b = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hlen3 : ∀ (a b : Fin n), mate a = some b → ∀ (fu fv : Fin n), fu ≠ fv →
      vfree fu = true → vfree fv = true →
      ∀ h1 : min fu a < max fu a, (∃ eid, handles eid = some ⟨min fu a, max fu a, h1⟩) →
      ∀ h2 : min fv b < max fv b, ¬∃ eid, handles eid = some ⟨min fv b, max fv b, h2⟩) :
    NSActiveInv n mCap w base handles mate vfree pend y :=
  ⟨hby, nsBaseRegs_of_eq hbr (fun i hi => hreg i (by omega)),
   by rw [hreg nsDelta (by decide), hreg nsMEpoch (by decide)]; exact hdel,
   by rw [hreg nsMCur (by decide), hreg nsMEpoch (by decide)]; exact hle1,
   hGy, hMy, hvf, hpm, hlen1, hlen3⟩
private theorem nsFreeToggle_of_eq {n mCap w base : ℕ} (addFree : Bool) (rU : Fin rNS)
    (hrU : rU = nsT0 ∨ rU = nsT1)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool} {u : Fin n}
    {x z : Data rNS} (hbr : NSBaseRegs n mCap base x)
    (hG : NSGraphInv n mCap base handles vfree x) (hvu : vfree u = !addFree)
    (hbz : z.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i)
    (hmem : z.mem = x.mem) (hru : z.regs rU = u.val) :
    ∃ y, ExecWithin w (if addFree then nsMarkFreeCode rU else nsMarkNotFreeCode rU) z y
        (27 * nsDegOf n base x u + 7) ∧
      y.Bounded w ∧ (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) ∧
      (∀ i : Fin rNS, i = nsT0 ∨ i = nsT1 → y.regs i = z.regs i) ∧
      (∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
      NSGraphInv n mCap base handles (Function.update vfree u addFree) y := by
  have hbrz := nsBaseRegs_of_eq hbr (fun i hi => hreg i (by omega))
  have hGz := nsGraphInv_of_mem (hreg nsMCur (by decide)) (fun _ _ _ => congrFun hmem _) hG
  obtain ⟨y, hy_ex, hyb, hyr, hym, hyG⟩ :=
    nsFreeToggle_exec addFree rU hrU hSpace hVal hbz hbrz hru hGz hvu
  have hdeg : nsDegOf n base z u = nsDegOf n base x u := congrFun hmem _
  exact ⟨y, hdeg ▸ hy_ex, hyb, fun i hi => (hyr i (Or.inl (by omega))).trans (hreg i hi),
    fun i hi => hyr i (Or.inr hi), fun a ha => (hym a ha).trans (congrFun hmem a), hyG⟩
private theorem nsActiveInv_of_mem_eq {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {pend : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree pend x)
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 22 → y.regs i = x.regs i)
    (hmem : y.mem = x.mem) : NSActiveInv n mCap w base handles mate vfree pend y :=
  ⟨hby, nsBaseRegs_of_eq hA.right.left (fun i hi => hreg i (by omega)),
   by rw [hreg nsDelta (by decide), hreg nsMEpoch (by decide)]; exact hA.right.right.left,
   by rw [hreg nsMCur (by decide), hreg nsMEpoch (by decide)]; exact hA.right.right.right.left,
   nsGraphInv_of_mem (hreg nsMCur (by decide)) (fun _ _ _ => congrFun hmem _)
     hA.right.right.right.right.left,
   nsMateInv_of_mem (hreg nsMatchCnt (by decide)) (fun _ _ _ => congrFun hmem _)
     hA.right.right.right.right.right.left,
   hA.right.right.right.right.right.right⟩
private theorem nsActiveInv_insert_head {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x) :
    mate u = none ∧ vfree u = false := by
  have hvf := hA.right.right.right.right.right.right.left
  have hpm := hA.right.right.right.right.right.right.right.left
  refine ⟨hpm u (Finset.mem_insert_self u restP), ?_⟩
  cases hv : vfree u with
  | false => rfl
  | true => exact absurd (Finset.mem_insert_self u restP) ((hvf u).mp hv).right
private theorem nsMateOf_update_pair {n base : ℕ} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} {va vb : Option (Fin n)}
    (hM : ∀ u, nsMateOf base x u = match mate u with | none => 0 | some v => v.val + 1)
    (hma : y.mem (base + a.val) = match va with | none => 0 | some v => v.val + 1)
    (hmb : y.mem (base + b.val) = match vb with | none => 0 | some v => v.val + 1)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    ∀ u, nsMateOf base y u = match Function.update (Function.update mate a va) b vb u with
      | none => 0 | some v => v.val + 1 := fun u => by
  by_cases hu1 : u = b
  · subst hu1
    simp [nsMateOf, hmb]
  · by_cases hu2 : u = a
    · subst hu2
      simp [hu1, nsMateOf, hma]
    · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2, nsMateOf]
      exact (hmo u hu2 hu1).trans (hM u)
private theorem filter_isSome_update_pair {n : ℕ} (mate : Fin n → Option (Fin n))
    {a b : Fin n} (va vb : Option (Fin n)) (hv : va.isSome = true ∧ vb.isSome = true) :
    (Finset.univ.filter fun u : Fin n =>
        (Function.update (Function.update mate a va) b vb u).isSome) =
      insert b (insert a (Finset.univ.filter fun u : Fin n => (mate u).isSome)) := by
  rw [Finset.filter_apply_update_of_pos (Finset.mem_univ b)
      (fun _ (o : Option (Fin n)) => o.isSome = true) (Function.update mate a va) vb hv.2,
    Finset.filter_apply_update_of_pos (Finset.mem_univ a)
      (fun _ (o : Option (Fin n)) => o.isSome = true) mate va hv.1]
private theorem nsMod_free {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ a, a < base + 3 * n ∨ (base + 5 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a → m₂ a = m₁ a) :
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint m₁ m₂ := fun a ha => by
  simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
  exact hm a (by omega)
private theorem nsMod_dll {n mCap base : ℕ} {m₁ m₂ : ℕ → ℕ} (isF : Bool)
    (hm : ∀ a, (if isF then a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
    base + 5 * n + 12 * mCap ≤ a
    else a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a) → m₂ a = m₁ a) :
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint m₁ m₂ := fun a ha => by
  simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
  cases isF <;> exact hm a (by simp; omega)
private theorem nsMatchPair_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} (hab : a ≠ b) (ha : mate a = none) (hb_m : mate b = none)
    (hedge : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt + 1)
    (hma : y.mem (base + a.val) = b.val + 1) (hmb : y.mem (base + b.val) = a.val + 1)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update mate a (some b)) b (some a)) y := by
  refine ⟨nsMateOf_update_pair hM.mate_eq hma hmb hmo, ?_, ?_, ?_, ?_⟩
  · have hfilt := filter_isSome_update_pair mate (a := a) (b := b) (some b) (some a) ⟨rfl, rfl⟩
    have hna : a ∉ Finset.univ.filter fun u : Fin n => (mate u).isSome := by simp [ha]
    have hnb : b ∉ Finset.univ.filter fun u : Fin n => (mate u).isSome := by simp [hb_m]
    have hmc0 := hM.matchCnt_eq
    rw [hfilt]
    finset_card
  · intro u v huv
    by_cases hu1 : u = b
    · subst hu1
      simp only [Function.update_self, Option.some.injEq] at huv
      subst huv
      simp [hab]
    · by_cases hu2 : u = a
      · subst hu2
        simp only [Function.update_of_ne hu1, Function.update_self, Option.some.injEq] at huv
        subst huv
        simp
      · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2] at huv
        have hv1 : v ≠ b := fun e => by
          subst e
          have := hM.mate_symm u v huv
          rw [hb_m] at this
          cases this
        have hv2 : v ≠ a := fun e => by
          subst e
          have := hM.mate_symm u v huv
          rw [ha] at this
          cases this
        simp [hv1, hv2, hM.mate_symm u v huv]
  · intro u hu
    by_cases hu1 : u = b
    · subst hu1
      simp only [Function.update_self, Option.some.injEq] at hu
      exact hab hu
    · by_cases hu2 : u = a
      · subst hu2
        simp only [Function.update_of_ne hu1, Function.update_self, Option.some.injEq] at hu
        exact hab hu.symm
      · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2] at hu
        exact hM.mate_irrefl u hu
  · intro u v hlt huv
    by_cases hu1 : u = b
    · subst hu1
      simp only [Function.update_self, Option.some.injEq] at huv
      subst huv
      obtain ⟨eid, heid⟩ := hedge
      refine ⟨eid, heid.trans (congrArg some ?_)⟩
      simp [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le]
    · by_cases hu2 : u = a
      · subst hu2
        simp only [Function.update_of_ne hu1, Function.update_self, Option.some.injEq] at huv
        subst huv
        obtain ⟨eid, heid⟩ := hedge
        refine ⟨eid, heid.trans (congrArg some ?_)⟩
        simp [UndirectedEdge.mkUnordered, hlt]
      · simp only [Function.update_of_ne hu1, Function.update_of_ne hu2] at huv
        exact hM.mate_mem u v hlt huv
private theorem nsMatchPairCode_exec {n mCap w base : ℕ} (rA rB : Fin rNS)
    (hr : (rA = nsT0 ∧ rB = nsT1) ∨ (rA = nsT0 ∧ rB = nsT2) ∨ (rA = nsArg1 ∧ rB = nsArg2))
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {a b : Fin n} {x : Data rNS} (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (hra : x.regs rA = a.val) (hrb : x.regs rB = b.val)
    (hab : a ≠ b) (ha : mate a = none) (hb_m : mate b = none)
    (hedge : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered a b hab))
    (hM : NSMateInv n mCap base handles mate x) :
    ∃ y, ExecWithin w (nsMatchPairCode rA rB) x y 7 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i ≠ nsMatchCnt → i ≠ nsT6 → i ≠ nsT7 → y.regs i = x.regs i) ∧
    y.regs nsMatchCnt = x.regs nsMatchCnt + 1 ∧
    (∀ addr, addr < base ∨ base + n ≤ addr → y.mem addr = x.mem addr) ∧
    NSMateInv n mCap base handles
    (Function.update (Function.update mate a (some b)) b (some a)) y := by
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hmc_le : x.regs nsMatchCnt ≤ n := by
    have := hM.matchCnt_eq
    have hcard : (Finset.univ.filter fun u : Fin n => (mate u).isSome).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · refine WP.exists_execWithin (WP.bounded hb ?_)
    wram_exec [nsMatchPairCode, hbr.regs_mateBase, hbr.regs_oneP, hra, hrb]
    · intro hby
      refine ⟨le_rfl, hby, fun i h1 h2 h3 => by
          simp only [Data.write_regs, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
            Data.set_regs_of_ne h3],
        by wram_simp, fun addr haddr => by rcases haddr with h1 | h2 <;> wram_simp,
        nsMatchPair_mateInv hab ha hb_m hedge hM (by wram_simp)
          (by have := Fin.val_ne_of_ne hab; wram_simp) (by wram_simp)
          (fun v hv1 hv2 => by
            have := Fin.val_ne_of_ne hv1
            have := Fin.val_ne_of_ne hv2
            wram_simp)⟩

private theorem nsAdjHalfEdge_tgt_inj {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS} {u : Fin n}
    (hG : NSGraphInv n mCap base handles vfree x)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    {h₁ h₂ : Fin (2 * mCap)} (hm₁ : h₁ ∈ adjLists u) (hm₂ : h₂ ∈ adjLists u)
    (heq : (match handles ⟨h₁.val / 2, by omega⟩ with
        | none => u | some e => if h₁.val % 2 = 0 then e.hi else e.lo) =
      (match handles ⟨h₂.val / 2, by omega⟩ with
        | none => u | some e => if h₂.val % 2 = 0 then e.hi else e.lo)) :
    h₁ = h₂ := by
  have ho1 : nsAdjOwner handles h₁ = some u := (hDll.mem_iff u h₁).mp hm₁
  have ho2 : nsAdjOwner handles h₂ = some u := (hDll.mem_iff u h₂).mp hm₂
  obtain ⟨e₁, w₁, hopt1, hw1, hne1, _, _, _⟩ := nsHeTo_of_adjOwner hG ho1
  obtain ⟨e₂, w₂, hopt2, hw2, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ho2
  simp only [hopt1, hopt2] at heq
  rw [← hw1, ← hw2] at heq
  subst heq
  have he_eq : e₁ = e₂ := (nsAdjOwner_mkUnordered hopt1 ho1 hw1 hne1).trans
    (nsAdjOwner_mkUnordered hopt2 ho2 hw2 hne1).symm
  have heid_eq : (⟨h₁.val / 2, by omega⟩ : Fin mCap) = ⟨h₂.val / 2, by omega⟩ :=
    hG.handles_inj _ _ e₁ hopt1 (he_eq ▸ hopt2)
  have hdiv_eq : h₁.val / 2 = h₂.val / 2 := congrArg Fin.val heid_eq
  have hmod_eq : h₁.val % 2 = h₂.val % 2 := by
    subst he_eq
    simp only [nsAdjOwner, hopt1] at ho1
    simp only [nsAdjOwner, hopt2] at ho2
    by_cases p1 : h₁.val % 2 = 0 <;> by_cases p2 : h₂.val % 2 = 0 <;>
      simp only [p1, p2, ↓reduceIte, Option.some.injEq] at ho1 ho2
    · omega
    · exact absurd (ho1.trans ho2.symm) (ne_of_lt e₁.lt)
    · exact absurd (ho2.trans ho1.symm) (ne_of_lt e₁.lt)
    · omega
  exact Fin.ext (by omega)

/-- Markov/pigeonhole lemma on vertex degrees: if `mCur ≤ 2 * mEpoch`, `delta = √(2 * mEpoch) + 1`,
`deg(u) > 2 * delta`, and every neighbor `a` of `u` is matched (`mate a = some b`), then within the
first `2 * delta + 1` entries of `adjLists u` there is a neighbor `a` with `deg(mate a) < delta`. -/
private theorem nsMarkov_low_deg {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {mate : Fin n → Option (Fin n)} {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x) (hM : NSMateInv n mCap base handles mate x)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hDeg : ∀ v, nsDegOf n base x v = (adjLists v).length)
    (hdel : x.regs nsDelta = Nat.sqrt (2 * x.regs nsMEpoch) + 1)
    (hle : x.regs nsMCur ≤ 2 * x.regs nsMEpoch)
    {u : Fin n} (hhigh : 2 * x.regs nsDelta < nsDegOf n base x u)
    (hall_m : ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
    w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome) :
    ∃ h ∈ (adjLists u).take (2 * x.regs nsDelta + 1),
    ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧ w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
    mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta := by
  let k := 2 * x.regs nsDelta + 1
  let L := (adjLists u).take k
  have hLlen : L.length = k := List.length_take_of_le (by rw [← hDeg u]; omega)
  have hLnd : L.Nodup := (hDll.ind u).nodup.take
  let tgt (h : Fin (2 * mCap)) : Fin n :=
    match handles ⟨h.val / 2, by omega⟩ with
    | none => u
    | some e => if h.val % 2 = 0 then e.hi else e.lo
  let bOf (h : Fin (2 * mCap)) : Fin n := (mate (tgt h)).getD u
  have hb_inj : ∀ h₁ ∈ L, ∀ h₂ ∈ L, bOf h₁ = bOf h₂ → h₁ = h₂ := by
    intro h₁ hm₁ h₂ hm₂ heq
    have ho1 : nsAdjOwner handles h₁ = some u := (hDll.mem_iff u h₁).mp (List.mem_of_mem_take hm₁)
    have ho2 : nsAdjOwner handles h₂ = some u := (hDll.mem_iff u h₂).mp (List.mem_of_mem_take hm₂)
    obtain ⟨e₁, w₁, hopt1, hw1, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ho1
    obtain ⟨e₂, w₂, hopt2, hw2, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ho2
    have hm1 := hall_m h₁ (List.mem_of_mem_take hm₁) e₁ w₁ hopt1 hw1
    have hm2 := hall_m h₂ (List.mem_of_mem_take hm₂) e₂ w₂ hopt2 hw2
    cases hmw1 : mate w₁ with
    | none => simp [hmw1] at hm1
    | some b₁ =>
      cases hmw2 : mate w₂ with
      | none => simp [hmw2] at hm2
      | some b₂ =>
        have hb1 : bOf h₁ = b₁ := by simp [bOf, tgt, hopt1, ← hw1, hmw1]
        have hb2 : bOf h₂ = b₂ := by simp [bOf, tgt, hopt2, ← hw2, hmw2]
        rw [hb1, hb2] at heq
        subst heq
        have hw_eq : w₁ = w₂ := by
          have s1 := hM.mate_symm w₁ b₁ hmw1
          have s2 := hM.mate_symm w₂ b₁ hmw2
          rw [s1, Option.some.injEq] at s2
          exact s2
        exact nsAdjHalfEdge_tgt_inj hG hDll (List.mem_of_mem_take hm₁) (List.mem_of_mem_take hm₂)
          (by simp [hopt1, hopt2, ← hw1, ← hw2, hw_eq])
  by_contra hno
  push Not at hno
  let B : Finset (Fin n) := L.toFinset.image bOf
  have hBcard : B.card = k := by
    rw [Finset.card_image_of_injOn (fun a ha b hb h =>
      hb_inj a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) h),
      List.toFinset_card_of_nodup hLnd, hLlen]
  have hBdeg : ∀ b ∈ B, x.regs nsDelta ≤ nsDegOf n base x b := by
    intro b hb
    obtain ⟨h, hm, rfl⟩ := Finset.mem_image.mp hb
    have hmL : h ∈ L := List.mem_toFinset.mp hm
    have ho : nsAdjOwner handles h = some u := (hDll.mem_iff u h).mp (List.mem_of_mem_take hmL)
    obtain ⟨e, w, hopt, hw, _, _, _, _⟩ := nsHeTo_of_adjOwner hG ho
    have hms := hall_m h (List.mem_of_mem_take hmL) e w hopt hw
    cases hmw : mate w with
    | none => simp [hmw] at hms
    | some b₀ =>
      have : bOf h = b₀ := by simp [bOf, tgt, hopt, ← hw, hmw]
      rw [this]
      exact hno h hmL e w b₀ hopt hw hmw
  have hsum_ge : k * x.regs nsDelta ≤ ∑ v : Fin n, nsDegOf n base x v := by
    calc k * x.regs nsDelta
        = ∑ _b ∈ B, x.regs nsDelta := by rw [Finset.sum_const, hBcard, smul_eq_mul]
      _ ≤ ∑ b ∈ B, nsDegOf n base x b := Finset.sum_le_sum hBdeg
      _ ≤ ∑ v : Fin n, nsDegOf n base x v :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [nsGraphInv_sum_deg hG] at hsum_ge
  have hsq : 2 * x.regs nsMEpoch < x.regs nsDelta * x.regs nsDelta := by
    rw [hdel]
    exact Nat.lt_succ_sqrt (2 * x.regs nsMEpoch)
  dsimp only [k] at hsum_ge
  nlinarith
private theorem nsUnmatch_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {a b : Fin n} (hab : mate a = some b)
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt - 1)
    (hma : y.mem (base + a.val) = 0) (hmb : y.mem (base + b.val) = 0)
    (hmo : ∀ v : Fin n, v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles (Function.update (Function.update mate a none) b none) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  let m' := Function.update (Function.update mate a none) b none
  refine ⟨nsMateOf_update_pair hM.mate_eq hma hmb hmo, ?_, ?_, ?_, ?_⟩
  · have hrestore : Function.update (Function.update m' a (some b)) b (some a) = mate := by
      funext u
      by_cases h1 : u = b
      · subst h1
        simp [hba]
      · by_cases h2 : u = a
        · subst h2
          simp [h1, hab]
        · simp [m', h1, h2]
    have hfilt := hrestore ▸ filter_isSome_update_pair m' (some b) (some a) ⟨rfl, rfl⟩
    have hna : a ∉ Finset.univ.filter fun u : Fin n => (m' u).isSome := by simp [m', hab_ne]
    have hnb : b ∉ Finset.univ.filter fun u : Fin n => (m' u).isSome := by simp [m']
    have hm0 := hM.matchCnt_eq
    rw [hfilt] at hm0
    change 2 * y.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (m' u).isSome).card
    finset_card
  · intro u v huv
    by_cases h1 : u = b
    · subst h1
      simp at huv
    · by_cases h2 : u = a
      · subst h2
        simp [h1] at huv
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at huv
        have hvu := hM.mate_symm u v huv
        have hv1 : v ≠ b := fun e => by
          rw [e, hba, Option.some.injEq] at hvu
          exact h2 hvu.symm
        have hv2 : v ≠ a := fun e => by
          rw [e, hab, Option.some.injEq] at hvu
          exact h1 hvu.symm
        simp [hv1, hv2, hvu]
  · intro u hu
    by_cases h1 : u = b
    · subst h1
      simp at hu
    · by_cases h2 : u = a
      · subst h2
        simp [h1] at hu
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at hu
        exact hM.mate_irrefl u hu
  · intro u v hlt huv
    by_cases h1 : u = b
    · subst h1
      simp at huv
    · by_cases h2 : u = a
      · subst h2
        simp [h1] at huv
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at huv
        exact hM.mate_mem u v hlt huv
private theorem nsSwap_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {u a b : Fin n} (hua : u ≠ a) (hu : mate u = none) (hab : mate a = some b)
    (he1 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a hua))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt)
    (hmu : y.mem (base + u.val) = a.val + 1) (hma : y.mem (base + a.val) = u.val + 1)
    (hmb : y.mem (base + b.val) = 0)
    (hmo : ∀ v : Fin n, v ≠ u → v ≠ a → v ≠ b → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update (Function.update mate u (some a)) a (some u)) b none) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  have hub_ne : u ≠ b := fun e => by
    subst e
    rw [hba] at hu
    cases hu
  have hmt_pos : 0 < x.regs nsMatchCnt := by
    have hmem : a ∈ Finset.univ.filter fun v : Fin n => (mate v).isSome := by simp [hab]
    have := Finset.card_pos.mpr ⟨a, hmem⟩
    have := hM.matchCnt_eq
    omega
  let xm : Data rNS :=
    ((x.write (base + a.val) 0).write (base + b.val) 0).set nsMatchCnt (x.regs nsMatchCnt - 1)
  have hMm : NSMateInv n mCap base handles (Function.update (Function.update mate a none) b none)
    xm := nsUnmatch_mateInv hab hM (by simp [xm])
      (by
        have := Fin.val_ne_of_ne hab_ne
        simp [xm, Data.write_mem,
          Function.update_of_ne (by omega : base + a.val ≠ base + b.val)])
      (by simp [xm, Data.write_mem])
      (fun v hva hvb => by
        have := Fin.val_ne_of_ne hva
        have := Fin.val_ne_of_ne hvb
        simp [xm, Data.write_mem, Function.update_of_ne (by omega : base + v.val ≠ base + b.val),
          Function.update_of_ne (by omega : base + v.val ≠ base + a.val)])
  have hM2 := nsMatchPair_mateInv hua (by simp [hub_ne, hua, hu]) (by simp [hab_ne]) he1 hMm
    (by simp only [xm, Data.set_regs_self]; omega) hmu hma (fun v hvu hva => by
      by_cases hvb : v = b
      · subst hvb
        simp [xm, Data.write_mem, hmb]
      · have := Fin.val_ne_of_ne hva
        have := Fin.val_ne_of_ne hvb
        simp [xm, Data.write_mem, Function.update_of_ne (by omega : base + v.val ≠ base + b.val),
          Function.update_of_ne (by omega : base + v.val ≠ base + a.val), hmo v hvu hva hvb])
  have hfeq : Function.update
    (Function.update (Function.update (Function.update mate a none) b none) u (some a)) a (some u) =
      Function.update (Function.update (Function.update mate u (some a)) a (some u)) b none := by
    funext v
    by_cases h1 : v = a
    · subst h1
      simp [hab_ne]
    · by_cases h2 : v = u
      · subst h2
        simp [h1, hub_ne]
      · by_cases h3 : v = b
        · subst h3
          simp [h1, h2]
        · simp [h1, h2, h3]
  exact hfeq ▸ hM2
private theorem nsAugment_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x y : Data rNS} {u a b fb : Fin n} (hua : u ≠ a) (hbf : b ≠ fb) (huf : u ≠ fb)
    (hu : mate u = none) (hab : mate a = some b) (hfb : mate fb = none)
    (he1 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a hua))
    (he2 : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered b fb hbf))
    (hM : NSMateInv n mCap base handles mate x) (hmc : y.regs nsMatchCnt = x.regs nsMatchCnt + 1)
    (hmu : y.mem (base + u.val) = a.val + 1) (hma : y.mem (base + a.val) = u.val + 1)
    (hmb : y.mem (base + b.val) = fb.val + 1) (hmf : y.mem (base + fb.val) = b.val + 1)
    (hmo : ∀ v : Fin n,
    v ≠ u → v ≠ a → v ≠ b → v ≠ fb → y.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
    (Function.update (Function.update (Function.update (Function.update mate
    u (some a)) a (some u)) b (some fb)) fb (some b)) y := by
  have hba := hM.mate_symm a b hab
  have hab_ne : a ≠ b := fun e => hM.mate_irrefl a (e ▸ hab)
  have hub_ne : u ≠ b := fun e => by
    subst e
    rw [hba] at hu
    cases hu
  have haf_ne : a ≠ fb := fun e => by
    subst e
    rw [hab] at hfb
    cases hfb
  let xm : Data rNS :=
    ((x.write (base + u.val) (a.val + 1)).write (base + a.val) (u.val + 1)).write (base + b.val) 0
  have hMs := nsSwap_mateInv (y := xm) hua hu hab he1 hM rfl
    (by
      have := Fin.val_ne_of_ne hua
      have := Fin.val_ne_of_ne hub_ne
      dsimp only [xm]
      wram_simp)
    (by
      have := Fin.val_ne_of_ne hab_ne
      dsimp only [xm]
      wram_simp)
    (by dsimp only [xm]; wram_simp)
    (fun v hvu hva hvb => by
      have := Fin.val_ne_of_ne hvu
      have := Fin.val_ne_of_ne hva
      have := Fin.val_ne_of_ne hvb
      dsimp only [xm]
      wram_simp)
  have hM2 := nsMatchPair_mateInv (y := y) hbf
    (by simp) (by simp [hbf.symm, haf_ne.symm, huf.symm, hfb]) he2 hMs
    hmc hmb hmf (fun v hvb hvf => by
      by_cases hva : v = a
      · subst hva
        have := Fin.val_ne_of_ne hab_ne
        dsimp only [xm]
        wram_simp [hma]
      · by_cases hvu : v = u
        · subst hvu
          have := Fin.val_ne_of_ne hua
          have := Fin.val_ne_of_ne hub_ne
          dsimp only [xm]
          wram_simp [hmu]
        · have := Fin.val_ne_of_ne hvu
          have := Fin.val_ne_of_ne hva
          have := Fin.val_ne_of_ne hvb
          dsimp only [xm]
          wram_simp [hmo v hvu hva hvb hvf])
  have hfeq : Function.update
    (Function.update (Function.update (Function.update (Function.update mate
      u (some a)) a (some u)) b none) b (some fb)) fb (some b) =
      Function.update (Function.update (Function.update (Function.update mate
      u (some a)) a (some u)) b (some fb)) fb (some b) := by
    funext v
    by_cases h1 : v = fb
    · subst h1
      simp
    · by_cases h2 : v = b
      · subst h2
        simp [h1]
      · simp [h1, h2]
  exact hfeq ▸ hM2
private theorem nsActive_no_len3_of_zero_free {n mCap : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {u : Fin n} (h0 : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (_ : Fin n) (fu : Fin n) (_ : Fin n) (hfu : vfree fu = true) (h1 : min fu u < max fu u)
    (hm1 : ∃ eid, handles eid = some ⟨min fu u, max fu u, h1⟩) : False := by
  have hne : fu ≠ u := fun e => by
    subst e
    simp at h1
  refine h0 fu hne hfu ?_
  rw [UndirectedEdge.mkUnordered_eq_minmax hne h1]
  exact hm1
private theorem nsActive_mem_adjLists_of_edge {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {adjLists : Fin n → List (Fin (2 * mCap))} {x : Data rNS}
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    {u a : Fin n} (hne : u ≠ a) {eid : Fin mCap}
    (heid : handles eid = some (UndirectedEdge.mkUnordered u a hne)) :
    ∃ h ∈ adjLists u, handles ⟨h.val / 2, by omega⟩ = some (UndirectedEdge.mkUnordered u a hne) ∧
    a = (if h.val % 2 = 0 then (UndirectedEdge.mkUnordered u a hne).hi
    else (UndirectedEdge.mkUnordered u a hne).lo) := by
  by_cases hlt : u < a
  · refine ⟨⟨2 * eid.val, by omega⟩, (hDll.mem_iff u _).mpr ?_, ?_, ?_⟩
    · have hdiv : (⟨(2 * eid.val) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
      simp [nsAdjOwner, heid, UndirectedEdge.mkUnordered, hlt]
    · have hdiv : (⟨(2 * eid.val) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
      rw [hdiv]; exact heid
    · simp [UndirectedEdge.mkUnordered, hlt]
  · refine ⟨⟨2 * eid.val + 1, by omega⟩, (hDll.mem_iff u _).mpr ?_, ?_, ?_⟩
    · have hdiv : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
      simp [nsAdjOwner, hdiv, heid, UndirectedEdge.mkUnordered, hlt]
    · have hdiv : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by dsimp; omega)
      rw [hdiv]; exact heid
    · simp [UndirectedEdge.mkUnordered, hlt]
private theorem NSActiveInv.matchWithFree {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u w₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (hvf_w : vfree w₀ = true) (hby : y.Bounded w)
    (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles (Function.update vfree w₀ false) y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update mate u (some w₀)) w₀ (some u)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update mate u (some w₀)) w₀ (some u))
      (Function.update vfree w₀ false) restP y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_)
    (fun a b hab ha hb =>
      hlen1 a b hab (nsUpdate_false_true ha).left (nsUpdate_false_true hb).left)
    (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · by_cases hvw : v = w₀
    · subst hvw
      simp
    · by_cases hvu : v = u
      · subst hvu
        simp [hvw, hu_vf]
      · simp only [Function.update_of_ne hvw, Function.update_of_ne hvu]
        rw [hvf v]
        simp [hvu]
  · have hpu : p ≠ u := fun e => hun (e ▸ hp)
    have hpw : p ≠ w₀ := fun e => by
      subst e
      exact ((hvf p).mp hvf_w).right (Finset.mem_insert_of_mem hp)
    simp [hpw, hpu, hpm p (Finset.mem_insert_of_mem hp)]
  · obtain ⟨hf1, _⟩ := nsUpdate_false_true hfu
    obtain ⟨hf2, _⟩ := nsUpdate_false_true hfv
    have hw0 : ∀ (f : Fin n) (hne' : f ≠ w₀), vfree f = true →
        ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f w₀ hne') :=
      fun f hne' hf => hlen1 f w₀ hne' hf hvf_w
    by_cases ha1 : a = w₀
    · subst ha1
      exact nsActive_no_len3_of_zero_free hw0 b fu fv hf1 h1 hm1
    · by_cases ha2 : a = u
      · subst ha2
        simp only [Function.update_of_ne ha1, Function.update_self, Option.some.injEq] at hab
        subst hab
        exact nsActive_no_len3_of_zero_free hw0 a fv fu hf2 h2 hm2
      · simp only [Function.update_of_ne ha1, Function.update_of_ne ha2] at hab
        exact hlen3 a b hab fu fv hne hf1 hf2 h1 hm1 h2 hm2

private theorem nsSettleLow_posFree_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hfh_pos : 0 < nsFreeHeadOf n base x u) :
    ∃ y mate' vfree', ExecWithin w nsSettleLowCode x y (28 * degB + 40) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP y ∧
    NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true) := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨hb, hbr, _, _, hG, hM, hvf, _, _, _⟩ := hA
  have hu_lt := u.isLt
  obtain ⟨h₀, w₀, hw_ne, hfh_eq, hto_eq, hvf_w, hedge⟩ := nsFreeHead_pos_spec hG hfh_pos
  have hw_lt := w₀.isLt
  have hh0_lt := h₀.isLt
  have hw_mate : mate w₀ = none := ((hvf w₀).mp hvf_w).left
  suffices hwp : WP w nsSettleLowCode x fun y t =>
      ∃ mate' vfree', t ≤ 28 * degB + 40 ∧ NSActiveInv n mCap w base handles mate' vfree' restP y ∧
        NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true) by
    obtain ⟨y, t, he, mate', vfree', ht, rest⟩ := hwp
    exact ⟨y, mate', vfree', he.mono ht, rest⟩
  refine WP.bounded hb ?_
  wram_exec [nsSettleLowCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_oneP,
    hbr.regs_heToBase, ht0, show x.mem (base + 3 * n + u.val) = h₀.val + 1 from hfh_eq,
    show x.mem (base + 5 * n + 2 * mCap + h₀.val) = w₀.val from hto_eq]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      wram_bounded
      all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
    subst hz₁
    obtain ⟨z₂, h2_ex, h2_b, h2_r, h2_rt, h2_m, h2_G⟩ :=
      nsFreeToggle_of_eq false nsT1 (Or.inr rfl) hSpace hVal (u := w₀) hbr hG hvf_w hbz1
        (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt])
        rfl (by wram_simp)
    have hbr2 : NSBaseRegs n mCap base z₂ := nsBaseRegs_of_eq hbr (fun i hi => h2_r i (by omega))
    have hM2 : NSMateInv n mCap base handles mate z₂ :=
      nsMateInv_of_mem (h2_r nsMatchCnt (by decide)) (fun a _ _ => h2_m a (Or.inl (by omega))) hM
    have hedge' : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u w₀ hw_ne.symm) := by
      rw [UndirectedEdge.mkUnordered_symm hw_ne.symm]
      exact hedge
    obtain ⟨y, h3_ex, h3_b, h3_r, _, h3_m, h3_M⟩ :=
      nsMatchPairCode_exec nsT0 nsT1 (Or.inl ⟨rfl, rfl⟩) hSpace hVal h2_b hbr2
        ((h2_rt nsT0 (Or.inl rfl)).trans (by wram_simp [ht0]))
        ((h2_rt nsT1 (Or.inr rfl)).trans (by wram_simp)) hw_ne.symm hu_mate hw_mate hedge' hM2
    have hdeg_w : nsDegOf n base x w₀ ≤ degB := hFreeDeg w₀ hvf_w
    refine WP.of_execWithin h2_ex (WP.of_execWithin h3_ex fun _ => ?_)
    have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : y.regs i = x.regs i :=
      (h3_r i hne (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))).trans (h2_r i hi)
    have hGy : NSGraphInv n mCap base handles (Function.update vfree w₀ false) y :=
      nsGraphInv_of_mem (h3_r nsMCur (by decide) (by decide) (by decide))
        (fun a h1 _ => h3_m a (Or.inr h1)) h2_G
    exact ⟨_, Function.update vfree w₀ false, by omega,
      hA.matchWithFree hun hvf_w h3_b
        (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide))) hGy h3_M,
      NSFrame.of_reg_mem hreg_p
        (fun v => (h3_m _ (Or.inr (by omega))).trans (h2_m _ (Or.inl (by have := v.isLt; omega))))
        (fun a h1 h2 => (h3_m a (Or.inr (by omega))).trans (h2_m a (Or.inr (Or.inl (by omega)))))
        (esModifies_trans (nsMod_free h2_m) (fun a ha => h3_m a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega))),
      fun f hf => (nsUpdate_false_true hf).left⟩

private structure NSSettleLowScanInv (n mCap w base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) (mate : Fin n → Option (Fin n))
    (adjLists : Fin n → List (Fin (2 * mCap))) (u : Fin n) (x : Data rNS)
    (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  mem : z.mem = x.mem
  regs : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i
  t0 : z.regs nsT0 = u.val
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT1) rem
  done : ∀ h ∈ adjLists u, h ∉ rem → ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
    a = (if h.val % 2 = 0 then e.hi else e.lo) →
    ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0

private theorem NSActiveInv.matchPending {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_vf : vfree a₀ = false)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update mate u (some a₀)) a₀ (some u)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update mate u (some a₀)) a₀ (some u))
      vfree (restP.erase a₀) y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_) hlen1
    (fun c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · by_cases hv1 : v = a₀
    · subst hv1
      simp [ha0_vf]
    · by_cases hv2 : v = u
      · subst hv2
        simp [hv1, hu_vf]
      · simp only [Function.update_of_ne hv1, Function.update_of_ne hv2]
        rw [hvf v]
        simp [hv1, hv2]
  · have hp1 : p ≠ a₀ := (Finset.mem_erase.mp hp).left
    have hp2 : p ≠ u := fun e => hun (e ▸ (Finset.mem_erase.mp hp).right)
    simp [hp1, hp2, hpm p (Finset.mem_insert_of_mem (Finset.mem_erase.mp hp).right)]
  · by_cases hc1 : c = a₀
    · subst hc1
      simp only [Function.update_self, Option.some.injEq] at hcd
      subst hcd
      exact nsActive_no_len3_of_zero_free hu_no_free c fv fu hfv h2 hm2
    · by_cases hc2 : c = u
      · subst hc2
        exact nsActive_no_len3_of_zero_free hu_no_free d fu fv hfu h1 hm1
      · simp only [Function.update_of_ne hc1, Function.update_of_ne hc2] at hcd
        exact hlen3 c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2

private theorem NSMateInv.mem_ne_zero_of_some {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {x : Data rNS} {u w : Fin n} (hM : NSMateInv n mCap base handles mate x)
    (hm : mate u = some w) : x.mem (base + u.val) ≠ 0 := by
  have h := hM.mate_eq u
  rw [hm] at h
  change x.mem (base + u.val) = w.val + 1 at h
  omega

private theorem nsSetT1Zero_exec {n mCap w base : ℕ} {x z₂ : Data rNS}
    (hb2 : z₂.Bounded w) (hbr2 : NSBaseRegs n mCap base z₂)
    (hr2 : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → z₂.regs i = x.regs i) :
    ExecWithin w (ram_exact[ nsT1 ← nsZeroP ] : Code .exact rNS) z₂ (z₂.set nsT1 0) 1 ∧
      (z₂.set nsT1 0).Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → (z₂.set nsT1 0).regs i = x.regs i) :=
  ⟨⟨1, le_rfl, Exec.op (by simp [Op.eval_copy, hbr2.regs_zeroP])⟩,
   ⟨fun i => by
     by_cases h : i = nsT1
     · subst h
       simp [Data.set_regs_self]
     · simpa [Data.set_regs_of_ne h] using hb2.left i, hb2.right⟩,
   fun i hi hne => (Data.set_regs_of_ne (nsReg_ne hi (by decide)) _).trans (hr2 i hi hne)⟩

private theorem nsScratch3_props {w : ℕ} {x z : Data rNS} {r₁ r₂ r₃ : Fin rNS} {v₁ v₂ v₃ : ℕ}
    (hb : x.Bounded w) (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (hz : z = ((x.set r₁ v₁).set r₂ v₂).set r₃ v₃)
    (hr₁ : 27 < r₁.val := by decide) (hr₂ : 27 < r₂.val := by decide)
    (hr₃ : 27 < r₃.val := by decide) :
    z.Bounded w ∧ z.mem = x.mem ∧ ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i := by
  subst hz
  refine ⟨?_, rfl, fun i hi => by
    simp only [Data.set_regs_of_ne (nsReg_ne hi hr₃), Data.set_regs_of_ne (nsReg_ne hi hr₂),
      Data.set_regs_of_ne (nsReg_ne hi hr₁)]⟩
  wram_bounded

private theorem nsScratch5_props {w : ℕ} {x z : Data rNS}
    {r₁ r₂ r₃ r₄ r₅ : Fin rNS} {v₁ v₂ v₃ v₄ v₅ : ℕ}
    (hb : x.Bounded w) (hv₁ : Fits w v₁) (hv₂ : Fits w v₂) (hv₃ : Fits w v₃)
    (hv₄ : Fits w v₄) (hv₅ : Fits w v₅)
    (hz : z = ((((x.set r₁ v₁).set r₂ v₂).set r₃ v₃).set r₄ v₄).set r₅ v₅)
    (hr₁ : 32 < r₁.val := by decide) (hr₂ : 32 < r₂.val := by decide)
    (hr₃ : 32 < r₃.val := by decide) (hr₄ : 32 < r₄.val := by decide)
    (hr₅ : 32 < r₅.val := by decide) :
    z.Bounded w ∧ z.mem = x.mem ∧ ∀ i : Fin rNS, i.val ≤ 32 → z.regs i = x.regs i := by
  subst hz
  refine ⟨?_, rfl, fun i hi => by
    simp only [Data.set_regs_of_ne (nsReg_ne hi hr₅), Data.set_regs_of_ne (nsReg_ne hi hr₄),
      Data.set_regs_of_ne (nsReg_ne hi hr₃), Data.set_regs_of_ne (nsReg_ne hi hr₂),
      Data.set_regs_of_ne (nsReg_ne hi hr₁)]⟩
  wram_bounded

private theorem nsSettleLowBody_matchPend_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = none)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ y, ExecWithin w nsSettleLowBody z y 15 ∧ y.regs nsT1 = 0 ∧ y.regs nsT0 = u.val ∧
      NSBaseRegs n mCap base y ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update mate u (some a₀)) a₀ (some u))
        vfree (restP.erase a₀) y ∧ NSFrame n mCap base x y := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have hh0_lt := h₀.isLt
  have ha0_lt := a₀.isLt
  have hma0_m : z.mem (base + a₀.val) = 0 := by
    rw [hS.mem]
    have := hM.mate_eq a₀
    rw [hma0] at this
    exact this
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, ht1_eq, show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from
      (congrFun hS.mem _).trans hto0, hma0_m]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      have := hS.bnd
      wram_bounded
      all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
    have hreg1 (i : Fin rNS) (hi : i.val ≤ 27) : z₁.regs i = x.regs i := by
      subst hz₁
      simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      exact hS.regs i hi
    have hm1_x : z₁.mem = x.mem := (by
      rw [hz₁]
      wram_simp : z₁.mem = z.mem).trans hS.mem
    have hbr1 : NSBaseRegs n mCap base z₁ := nsBaseRegs_of_eq hbr (fun i hi => hreg1 i (by omega))
    have hM1 : NSMateInv n mCap base handles mate z₁ :=
      nsMateInv_of_mem (hreg1 nsMatchCnt (by decide)) (fun a _ _ => congrFun hm1_x a) hM
    have ht0_1 : z₁.regs nsT0 = u.val := hz₁.symm ▸ by wram_simp [hS.t0]
    obtain ⟨z₂, h2_ex, hb2, h2_r, _, h2_m, h2_M⟩ :=
      nsMatchPairCode_exec nsT0 nsT2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hSpace hVal hbz1 hbr1
        ht0_1 (hz₁.symm ▸ by wram_simp) ha0_ne.symm hu_mate hma0 hedge_ua hM1
    have hbr2 : NSBaseRegs n mCap base z₂ :=
      nsBaseRegs_of_eq hbr1 (fun i hi =>
        h2_r i (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide)))
    obtain ⟨h0_ex, hby, hreg_p⟩ := nsSetT1Zero_exec hb2 hbr2 fun i hi hne =>
      (h2_r i hne (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))).trans (hreg1 i hi)
    refine WP.of_execWithin h2_ex (WP.of_execWithin h0_ex fun _ => ?_)
    have hbr_y : NSBaseRegs n mCap base (z₂.set nsT1 0) :=
      nsBaseRegs_of_eq hbr (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide)))
    have hm2_x (a : ℕ) (ha : base + n ≤ a) : z₂.mem a = x.mem a :=
      (h2_m a (Or.inr ha)).trans (congrFun hm1_x a)
    have hGy : NSGraphInv n mCap base handles vfree (z₂.set nsT1 0) :=
      nsGraphInv_of_mem (hreg_p nsMCur (by decide) (by decide)) (fun a h1 _ => hm2_x a h1) hG
    have hMy := nsMateInv_of_mem (x := z₂) (y := z₂.set nsT1 0) (by wram_simp)
      (fun _ _ _ => rfl) h2_M
    exact ⟨by omega, by wram_simp,
      (Data.set_regs_of_ne (by decide) _).trans
        ((h2_r nsT0 (by decide) (by decide) (by decide)).trans ht0_1),
      hbr_y,
      hA.matchPending hun ha0_vf hu_no_free hby
        (fun i hi => hreg_p i (by omega) (nsReg_ne hi (by decide))) hGy hMy,
      NSFrame.of_reg_mem hreg_p (fun v => hm2_x _ (by omega)) (fun a h1 _ => hm2_x a (by omega))
        (fun a ha => (h2_m a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega)).trans (congrFun hm1_x a))⟩

private theorem NSActiveInv.augmentLen3 {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ b₀ fb : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = some b₀)
    (hvf_fb : vfree fb = true)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles (Function.update vfree fb false) y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update (Function.update (Function.update mate
        u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀)) y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update (Function.update (Function.update mate
        u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀))
      (Function.update vfree fb false) restP y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  let vf' := Function.update vfree fb false
  have hsub_vf : ∀ f, vf' f = true → vfree f = true ∧ f ≠ fb := fun f hf => by
    by_cases hff : f = fb
    · subst hff
      simp [vf'] at hf
    · simp only [vf', Function.update_of_ne hff] at hf
      exact ⟨hf, hff⟩
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_)
    (fun c d hcd hc hd => hlen1 c d hcd (hsub_vf c hc).left (hsub_vf d hd).left)
    (fun c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · have hba0 := hM.mate_symm a₀ b₀ hma0
    by_cases hv1 : v = fb
    · subst hv1
      simp
    · by_cases hv2 : v = b₀
      · subst hv2
        have : vfree v = false := by
          cases hv : vfree v with
          | false => rfl
          | true =>
            have := ((hvf v).mp hv).left
            rw [hba0] at this
            cases this
        simp [hv1, this]
      · by_cases hv3 : v = a₀
        · subst hv3
          simp [hv1, hv2, ha0_vf]
        · by_cases hv4 : v = u
          · subst hv4
            simp [hv1, hv2, hv3, hu_vf]
          · simp only [Function.update_of_ne hv1, Function.update_of_ne hv2,
              Function.update_of_ne hv3, Function.update_of_ne hv4]
            rw [hvf v]
            simp [hv4]
  · have hpu : p ≠ u := fun e => hun (e ▸ hp)
    have hpm0 : mate p = none := hpm p (Finset.mem_insert_of_mem hp)
    have hpa : p ≠ a₀ := fun e => by rw [e, hma0] at hpm0; cases hpm0
    have hpb : p ≠ b₀ := fun e => by rw [e, hM.mate_symm a₀ b₀ hma0] at hpm0; cases hpm0
    have hpf : p ≠ fb := fun e => by
      subst e
      exact ((hvf p).mp hvf_fb).right (Finset.mem_insert_of_mem hp)
    simp [hpf, hpb, hpa, hpu, hpm0]
  · obtain ⟨hf1, _⟩ := hsub_vf fu hfu
    obtain ⟨hf2, _⟩ := hsub_vf fv hfv
    have hfb0 : ∀ (f : Fin n) (hne' : f ≠ fb), vfree f = true →
        ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f fb hne') :=
      fun f hne' hf => hlen1 f fb hne' hf hvf_fb
    by_cases hc1 : c = fb
    · subst hc1
      exact nsActive_no_len3_of_zero_free hfb0 d fu fv hf1 h1 hm1
    · by_cases hc2 : c = b₀
      · subst hc2
        simp only [Function.update_of_ne hc1, Function.update_self, Option.some.injEq] at hcd
        subst hcd
        exact nsActive_no_len3_of_zero_free hfb0 c fv fu hf2 h2 hm2
      · by_cases hc3 : c = a₀
        · subst hc3
          simp only [Function.update_of_ne hc1, Function.update_of_ne hc2,
            Function.update_self, Option.some.injEq] at hcd
          subst hcd
          exact nsActive_no_len3_of_zero_free hu_no_free c fv fu hf2 h2 hm2
        · by_cases hc4 : c = u
          · subst hc4
            exact nsActive_no_len3_of_zero_free hu_no_free d fu fv hf1 h1 hm1
          · simp only [Function.update_of_ne hc1, Function.update_of_ne hc2,
              Function.update_of_ne hc3, Function.update_of_ne hc4] at hcd
            exact hlen3 c d hcd fu fv hne hf1 hf2 h1 hm1 h2 hm2

private theorem nsSettleLow_augment_vals_ne {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {u a₀ b₀ fb : Fin n} {x : Data rNS} (hM : NSMateInv n mCap base handles mate x)
    (ha0_ne : a₀ ≠ u) (hfb_ne : fb ≠ b₀) (huf_ne : u ≠ fb)
    (hu_mate : mate u = none) (hma0 : mate a₀ = some b₀) (hfb_mate : mate fb = none) :
    a₀.val ≠ u.val ∧ fb.val ≠ b₀.val ∧ u.val ≠ fb.val ∧ a₀.val ≠ b₀.val ∧ u.val ≠ b₀.val ∧
      a₀.val ≠ fb.val := by
  have hba0 := hM.mate_symm a₀ b₀ hma0
  refine ⟨Fin.val_ne_of_ne ha0_ne, Fin.val_ne_of_ne hfb_ne, Fin.val_ne_of_ne huf_ne,
    Fin.val_ne_of_ne (fun e => hM.mate_irrefl a₀ (e ▸ hma0)),
    Fin.val_ne_of_ne (fun e => by
      subst e
      rw [hba0] at hu_mate
      cases hu_mate),
    Fin.val_ne_of_ne (fun e => by
      subst e
      rw [hma0] at hfb_mate
      cases hfb_mate)⟩

private theorem nsSettleLow_augment_mateInv {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {u a₀ b₀ fb : Fin n} {x z₁ : Data rNS}
    (ha0_ne : a₀ ≠ u) (hfb_ne : fb ≠ b₀) (huf_ne : u ≠ fb)
    (hu_mate : mate u = none) (hma0 : mate a₀ = some b₀) (hfb_mate : mate fb = none)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hedge_bf : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered fb b₀ hfb_ne))
    (hM : NSMateInv n mCap base handles mate x)
    (hmt : z₁.regs nsMatchCnt = x.regs nsMatchCnt + 1)
    (hmu : z₁.mem (base + u.val) = a₀.val + 1)
    (hma : z₁.mem (base + a₀.val) = u.val + 1)
    (hmb : z₁.mem (base + b₀.val) = fb.val + 1)
    (hmf : z₁.mem (base + fb.val) = b₀.val + 1)
    (hm_other : ∀ v : Fin n, v ≠ u → v ≠ a₀ → v ≠ b₀ → v ≠ fb →
      z₁.mem (base + v.val) = x.mem (base + v.val)) :
    NSMateInv n mCap base handles
      (Function.update (Function.update (Function.update (Function.update mate
        u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀)) z₁ :=
  nsAugment_mateInv ha0_ne.symm hfb_ne.symm huf_ne hu_mate hma0 hfb_mate hedge_ua
    ((UndirectedEdge.mkUnordered_symm hfb_ne.symm).symm ▸ hedge_bf)
    hM hmt hmu hma hmb hmf hm_other

private theorem nsSettleLowBody_augment_step {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ fb : Fin n} {h₀ hf : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (ha0_vf : vfree a₀ = false) (hma0 : mate a₀ = some b₀)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hfb_ne : fb ≠ b₀) (hfh_b : nsFreeHeadOf n base x b₀ = hf.val + 1)
    (hto_fb : nsHeToOf n mCap base x hf = fb.val) (hvf_fb : vfree fb = true)
    (hedge_bf : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered fb b₀ hfb_ne))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ y, ExecWithin w nsSettleLowBody z y (27 * degB + 46) ∧ y.regs nsT1 = 0 ∧
      y.regs nsT0 = u.val ∧ NSBaseRegs n mCap base y ∧
      NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update (Function.update mate
          u (some a₀)) a₀ (some u)) b₀ (some fb)) fb (some b₀))
        (Function.update vfree fb false) restP y ∧ NSFrame n mCap base x y := by
  obtain ⟨hu_mate, hu_vf⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, hvf, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have ⟨hh0_lt, ha0_lt, hb0_lt, hfb_lt, hhf_lt, hu_lt⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨h₀.isLt, a₀.isLt, b₀.isLt, fb.isLt, hf.isLt, u.isLt⟩
  have hfb_mate : mate fb = none := ((hvf fb).mp hvf_fb).left
  have huf_ne : u ≠ fb := fun e => by
    subst e
    rw [hu_vf] at hvf_fb
    cases hvf_fb
  have hmt_le : x.regs nsMatchCnt ≤ n := by
    have := hM.matchCnt_eq
    have : (Finset.univ.filter fun v : Fin n => (mate v).isSome).card ≤ n :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    rw [hS.mem]
    simpa [nsMateOf, hma0] using hM.mate_eq a₀
  have hz_mt : z.regs nsMatchCnt = x.regs nsMatchCnt := hS.regs nsMatchCnt (by decide)
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, hbrz.regs_freeHeadBase, ht1_eq, hS.t0,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m,
    show z.mem (base + 3 * n + b₀.val) = hf.val + 1 from (congrFun hS.mem _).trans hfh_b,
    show z.mem (base + 5 * n + 2 * mCap + hf.val) = fb.val from (congrFun hS.mem _).trans hto_fb]
  · refine WP.name fun z₁ hz₁ => ?_
    have hbz1 : z₁.Bounded w := by
      subst hz₁
      have := hS.bnd
      wram_bounded
      all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
    have hreg1 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : z₁.regs i = x.regs i := by
      subst hz₁
      simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
        nsSet_regs_of_gt]
      exact hS.regs i hi
    have hbr1 : NSBaseRegs n mCap base z₁ :=
      nsBaseRegs_of_eq hbr (fun i hi => hreg1 i (by omega) (nsReg_ne hi (by decide)))
    have hm1_hi (a : ℕ) (ha : base + n ≤ a) : z₁.mem a = x.mem a := by
      subst hz₁
      wram_simp [hS.mem]
    have hG1 : NSGraphInv n mCap base handles vfree z₁ :=
      nsGraphInv_of_mem (hreg1 nsMCur (by decide) (by decide)) (fun a h1 _ => hm1_hi a h1) hG
    have hne_all := nsSettleLow_augment_vals_ne hM ha0_ne hfb_ne huf_ne hu_mate hma0 hfb_mate
    have hM1 := nsSettleLow_augment_mateInv (z₁ := z₁) ha0_ne hfb_ne huf_ne hu_mate hma0 hfb_mate
      hedge_ua hedge_bf hM (by rw [hz₁]; wram_simp [hz_mt]) (by rw [hz₁]; wram_simp [hne_all])
      (by rw [hz₁]; wram_simp [hne_all]) (by rw [hz₁]; wram_simp [hne_all])
      (by rw [hz₁]; wram_simp [hne_all])
      (fun v hv1 hv2 hv3 hv4 => by
        have h1 := Fin.val_ne_of_ne hv1
        have h2 := Fin.val_ne_of_ne hv2
        have h3 := Fin.val_ne_of_ne hv3
        have h4 := Fin.val_ne_of_ne hv4
        subst hz₁
        wram_simp [hS.mem, h1, h2, h3, h4])
    have ht0_1 : z₁.regs nsT0 = u.val := hz₁.symm ▸ by wram_simp [hS.t0]
    obtain ⟨z₂, h2_ex, hb2, h2_r, h2_m, h2_G⟩ :=
      nsFreeToggle_exec false nsT1 (Or.inr rfl) hSpace hVal (u := fb) hbz1 hbr1
        (hz₁.symm ▸ by wram_simp) hG1 hvf_fb
    have hbr2 : NSBaseRegs n mCap base z₂ :=
      nsBaseRegs_of_eq hbr1 (fun i hi => h2_r i (Or.inl (by omega)))
    obtain ⟨h0_ex, hby, hreg_y⟩ := nsSetT1Zero_exec hb2 hbr2 fun i hi hne =>
      (h2_r i (Or.inl (by omega))).trans (hreg1 i hi hne)
    refine WP.of_execWithin h2_ex (WP.of_execWithin h0_ex fun _ => ?_)
    have hGy := nsGraphInv_of_mem (x := z₂) (y := z₂.set nsT1 0) (by wram_simp)
      (fun _ _ _ => rfl) h2_G
    have hMy := nsMateInv_of_mem (x := z₁) (y := z₂.set nsT1 0)
      ((Data.set_regs_of_ne (by decide) _).trans (h2_r nsMatchCnt (Or.inl (by decide))))
      (fun a _ h2 => h2_m a (Or.inl (by omega))) hM1
    have hdeg_fb : nsDegOf n base z₁ fb ≤ degB :=
      (hm1_hi _ (by omega)).trans_le (hFreeDeg fb hvf_fb)
    exact ⟨by omega, by wram_simp,
      (Data.set_regs_of_ne (by decide) _).trans ((h2_r nsT0 (Or.inr (Or.inl rfl))).trans ht0_1),
      nsBaseRegs_of_eq hbr (fun i hi => hreg_y i (by omega) (nsReg_ne hi (by decide))),
      hA.augmentLen3 hun ha0_vf hma0 hvf_fb hu_no_free hby
        (fun i hi => hreg_y i (by omega) (nsReg_ne hi (by decide))) hGy hMy,
      NSFrame.of_reg_mem hreg_y
        (fun v => (h2_m _ (Or.inl (by have := v.isLt; omega))).trans (hm1_hi _ (by omega)))
        (fun a h1 h2 => (h2_m a (Or.inr (Or.inl (by omega)))).trans (hm1_hi a (by omega)))
        (esModifies_trans (fun a ha => by
          subst hz₁
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          wram_simp [hS.mem]) (nsMod_free h2_m))⟩

private theorem nsSettleLowBody_advance_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ : Fin n} {e₀ : UndirectedEdge n} {h₀ : Fin (2 * mCap)}
    {rest : List (Fin (2 * mCap))} {x z : Data rNS}
    (hbr : NSBaseRegs n mCap base x) (hM : NSMateInv n mCap base handles mate x)
    (hopt0 : handles ⟨h₀.val / 2, by omega⟩ = some e₀)
    (ha0_def : a₀ = if h₀.val % 2 = 0 then e₀.hi else e₀.lo)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val) (hma0 : mate a₀ = some b₀)
    (hfb0 : nsFreeHeadOf n base x b₀ = 0)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x (h₀ :: rest) z) :
    ∃ z₁, ExecWithin w nsSettleLowBody z z₁ 15 ∧
      NSSettleLowScanInv n mCap w base handles mate adjLists u x rest z₁ := by
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, hind_r⟩ := hS.ind.cons_inv
  have hh0_lt := h₀.isLt
  have ha0_lt := a₀.isLt
  have hb0_lt := b₀.isLt
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    rw [hS.mem]
    have := hM.mate_eq a₀
    rw [hma0] at this
    exact this
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSettleLowBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_zeroP, hbrz.regs_freeHeadBase, hbrz.regs_adjNextBase, ht1_eq,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m, show z.mem (base + 3 * n + b₀.val) = 0 from (congrFun hS.mem _).trans hfb0]
  · intro hby
    refine ⟨by omega, hby, hS.mem, fun i hi => by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
        exact hS.regs i hi,
      by wram_simp [hS.t0],
      by
        wram_simp [hS.mem, nsAdjNextOf]
        exact hind_r,
      fun h hh hnr e a hopt ha => ?_⟩
    by_cases hhe : h = h₀
    · subst hhe
      rw [hopt0, Option.some.injEq] at hopt
      subst hopt
      rw [← ha0_def] at ha
      subst ha
      exact ⟨b₀, hma0, hfb0⟩
    · exact hS.done h hh (by simp [hhe, hnr]) e a hopt ha

private theorem nsSettleLow_loop_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hS : NSSettleLowScanInv n mCap w base handles mate adjLists u x rem z)
    (hrem_sub : ∀ h ∈ rem, h ∈ adjLists u) :
    ∃ y, ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) z y
        (17 * rem.length + 28 * degB + 46) ∧
      ((y.mem = x.mem ∧ y.Bounded w ∧ (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) ∧
        y.regs nsT0 = u.val ∧
        (∀ h ∈ adjLists u, ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
          a = (if h.val % 2 = 0 then e.hi else e.lo) →
          ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0)) ∨
      (∃ mate' vfree' restP', restP' ⊆ restP ∧ (mate' u).isSome ∧ y.regs nsT0 = u.val ∧
        NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
        NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → vfree f = true))) := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  induction rem generalizing z with
  | nil =>
    have ht10 : z.regs nsT1 = 0 := by
      have hind := hS.ind
      generalize h : z.regs nsT1 = t at hind
      cases hind
      rfl
    have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
    exact ⟨z, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hbrz.regs_zeroP, ht10])).mono
      (by omega), Or.inl ⟨hS.mem, hS.bnd, hS.regs, hS.t0, fun h hh => hS.done h hh (by simp)⟩⟩
  | cons h₀ rest ih =>
    have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
    obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
    have hown0 : nsAdjOwner handles h₀ = some u :=
      (hAdjDll.mem_iff u h₀).mp (hrem_sub h₀ (List.mem_cons_self ..))
    obtain ⟨e₀, a₀, hopt0, ha0_def, ha0_ne, hto0, _, _⟩ := nsHeTo_of_adjOwner hG hown0
    have hcond : (Cond.lt nsZeroP nsT1).Holds z := by
      simp [Cond.holds_lt, hbrz.regs_zeroP, ht1_eq]
    have hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm) := by
      refine ⟨⟨h₀.val / 2, by omega⟩, hopt0.trans (congrArg some ?_)⟩
      rw [← UndirectedEdge.mkUnordered_symm ha0_ne]
      exact nsAdjOwner_mkUnordered hopt0 hown0 ha0_def ha0_ne
    have ha0_vf : vfree a₀ = false := by
      cases hv : vfree a₀ with
      | false => rfl
      | true =>
        exfalso
        refine hu_no_free a₀ ha0_ne hv ?_
        rw [UndirectedEdge.mkUnordered_symm ha0_ne]
        exact hedge_ua
    cases hma0 : mate a₀ with
    | none =>
      obtain ⟨y, hy_ex, hyt1, hyt0, hbry, hAy, hFr⟩ :=
        nsSettleLowBody_matchPend_step hSpace hVal hA hun ha0_ne ha0_vf hma0 hto0 hedge_ua
          hu_no_free hS
      have hexit : ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) y y 2 :=
        .loop_exit (by simp [Cond.holds_lt, hbry.regs_zeroP, hyt1])
      exact ⟨y, (ExecWithin.loop_iter hcond hy_ex hexit).mono (by omega),
        Or.inr ⟨_, vfree, restP.erase a₀, Finset.erase_subset .., by simp [ha0_ne.symm], hyt0,
          hAy, hFr, fun _ h => h⟩⟩
    | some b₀ =>
      by_cases hfb_pos : 0 < nsFreeHeadOf n base x b₀
      · obtain ⟨hf, fb, hfb_ne, hfh_b, hto_fb, hvf_fb, hedge_bf⟩ :=
          nsFreeHead_pos_spec hG hfb_pos
        obtain ⟨y, hy_ex, hyt1, hyt0, hbry, hAy, hFr⟩ :=
          nsSettleLowBody_augment_step hSpace hVal hA hun ha0_ne ha0_vf hma0 hto0 hedge_ua hfb_ne
            hfh_b hto_fb hvf_fb hedge_bf hu_no_free hFreeDeg hS
        have hexit : ExecWithin w (.loop (.lt nsZeroP nsT1) nsSettleLowBody) y y 2 :=
          .loop_exit (by simp [Cond.holds_lt, hbry.regs_zeroP, hyt1])
        have huf_ne : u ≠ fb := fun e => by
          subst e
          rw [(nsActiveInv_insert_head hA).right] at hvf_fb
          cases hvf_fb
        have hub_ne : u ≠ b₀ := fun e => by
          rw [e, hM.mate_symm a₀ b₀ hma0] at hu_mate
          cases hu_mate
        exact ⟨y,
          (ExecWithin.loop_iter hcond hy_ex hexit).mono (by simp only [List.length_cons]; omega),
          Or.inr ⟨_, Function.update vfree fb false, restP, Finset.Subset.refl _,
            by simp [huf_ne, hub_ne, ha0_ne.symm], hyt0, hAy, hFr,
            fun f hf => (nsUpdate_false_true hf).left⟩⟩
      · obtain ⟨z₁, hz₁_ex, hI₁⟩ :=
          nsSettleLowBody_advance_step hSpace hbr hM hopt0 ha0_def hto0 hma0 (by omega) hS
        obtain ⟨y, hy_ex, hres⟩ := ih z₁ hI₁ (fun h hh => hrem_sub h (List.mem_cons_of_mem h₀ hh))
        exact ⟨y, (ExecWithin.loop_iter hcond hz₁_ex hy_ex).mono (by simp; omega), hres⟩

private theorem NSActiveInv.markFree {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hall_done : ∀ h ∈ adjLists u, ∀ e a, handles ⟨h.val / 2, by omega⟩ = some e →
      a = (if h.val % 2 = 0 then e.hi else e.lo) →
      ∃ b, mate a = some b ∧ nsFreeHeadOf n base x b = 0)
    (hyb : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hyG : NSGraphInv n mCap base handles (Function.update vfree u true) y)
    (hMy : NSMateInv n mCap base handles mate y) :
    NSActiveInv n mCap w base handles mate (Function.update vfree u true) restP y := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, hG, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  refine nsActiveInv_mk hyb hbr hdel hle1 hreg hyG hMy (fun v => ?_)
    (fun p hp => hpm p (Finset.mem_insert_of_mem hp))
    (fun a b hab ha hb => ?_) (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · by_cases hv : v = u
    · subst hv
      simp [hu_mate, hun]
    · simp only [Function.update_of_ne hv]
      rw [hvf v]
      simp [hv]
  · by_cases ha_u : a = u
    · subst ha_u
      simp only [Function.update_of_ne hab.symm] at hb
      rw [UndirectedEdge.mkUnordered_symm hab]
      exact hu_no_free b hab.symm hb
    · by_cases hb_u : b = u
      · subst hb_u
        simp only [Function.update_of_ne ha_u] at ha
        exact hu_no_free a hab ha
      · simp only [Function.update_of_ne ha_u, Function.update_of_ne hb_u] at ha hb
        exact hlen1 a b hab ha hb
  · have hno3 : ∀ (a' b' f : Fin n), mate a' = some b' → vfree f = true →
        ∀ (hu' : min u a' < max u a'), (∃ eid, handles eid = some ⟨min u a', max u a', hu'⟩) →
        ∀ (hf' : min f b' < max f b'), ¬∃ eid, handles eid = some ⟨min f b', max f b', hf'⟩ := by
      intro a' b' f hma' hff hu' hmu' hf' hmf'
      have hua : u ≠ a' := fun e => by subst e; simp at hu'
      obtain ⟨eid, heid⟩ : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a' hua) := by
        rw [UndirectedEdge.mkUnordered_eq_minmax hua hu']
        exact hmu'
      obtain ⟨h, hh, hopt, ha_def⟩ := nsActive_mem_adjLists_of_edge hAdjDll hua heid
      obtain ⟨b'', hmb'', hfb0⟩ := hall_done h hh _ a' hopt ha_def
      rw [hma', Option.some.injEq] at hmb''
      subst hmb''
      have hfb : f ≠ b' := fun e => by subst e; simp at hf'
      refine (nsFreeHead_zero_iff hG b').mp hfb0 f hfb hff ?_
      rw [UndirectedEdge.mkUnordered_eq_minmax hfb hf']
      exact hmf'
    by_cases hfu_u : fu = u
    · subst hfu_u
      simp only [Function.update_of_ne hne.symm] at hfv
      exact hno3 a b fv hab hfv h1 hm1 h2 hm2
    · by_cases hfv_u : fv = u
      · subst hfv_u
        simp only [Function.update_of_ne hfu_u] at hfu
        exact hno3 b a fu (hM.mate_symm a b hab) hfu h2 hm2 h1 hm1
      · simp only [Function.update_of_ne hfu_u, Function.update_of_ne hfv_u] at hfu hfv
        exact hlen3 a b hab fu fv hne hfu hfv h1 hm1 h2 hm2

private theorem nsSettleLowCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB) :
    ∃ y mate' vfree' restP', restP' ⊆ restP ∧
    ExecWithin w nsSettleLowCode x y (46 * nsDegOf n base x u + 28 * degB + 70) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
    NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → f = u ∨ vfree f = true) := by
  by_cases hfh_pos : 0 < nsFreeHeadOf n base x u
  · obtain ⟨y, m', vf', he, hAy, hFr, hvf_y⟩ :=
      nsSettleLow_posFree_exec hSpace hVal hA hun ht0 hFreeDeg hfh_pos
    exact ⟨y, m', vf', restP, Finset.Subset.refl _, he.mono (by omega), hAy, hFr,
      fun f hf => Or.inr (hvf_y f hf)⟩
  · obtain ⟨hu_mate, hu_vf⟩ := nsActiveInv_insert_head hA
    have ⟨hb, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
    have hu_lt := u.isLt
    have hfh0 : nsFreeHeadOf n base x u = 0 := by omega
    have hu_no_free := (nsFreeHead_zero_iff hG u).mp hfh0
    obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
    suffices hwp : WP w nsSettleLowCode x fun y t =>
        ∃ mate' vfree' restP', restP' ⊆ restP ∧ t ≤ 46 * nsDegOf n base x u + 28 * degB + 70 ∧
          NSActiveInv n mCap w base handles mate' vfree' restP' y ∧
          NSFrame n mCap base x y ∧ (∀ f, vfree' f = true → f = u ∨ vfree f = true) by
      obtain ⟨y, t, he, mate', vfree', restP', hsub, ht, rest⟩ := hwp
      exact ⟨y, mate', vfree', restP', hsub, he.mono ht, rest⟩
    refine WP.bounded hb ?_
    wram_exec [nsSettleLowCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_adjHeadBase,
      ht0, show x.mem (base + 3 * n + u.val) = 0 from hfh0]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
      have hI0 : NSSettleLowScanInv n mCap w base handles mate adjLists u x (adjLists u) z₀ := by
        subst hz₀
        exact ⟨hbz0, rfl,
          fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt],
          by wram_simp [ht0],
          by
            wram_simp [nsAdjHeadOf]
            exact hAdjDll.ind u,
          fun h hh hnr => absurd hh hnr⟩
      obtain ⟨z₁, hl_ex, hres⟩ := nsSettleLow_loop_exec hSpace hVal hA hun hAdjDll hu_no_free
        hFreeDeg (adjLists u) z₀ hI0 (fun _ h => h)
      refine WP.of_execWithin hl_ex ?_
      rcases hres with ⟨hz1m, _, hz1r, hz1t0, hall_done⟩ |
        ⟨mate', vfree', restP', hsub, hum_some, ht0_1, hA1, hFr1, hvf_sub⟩
      · have hbr1 : NSBaseRegs n mCap base z₁ :=
          nsBaseRegs_of_eq hbr (fun i hi => hz1r i (by omega))
        have hmu0 : z₁.mem (base + u.val) = 0 := by
          rw [hz1m]
          have := hM.mate_eq u
          rw [hu_mate] at this
          exact this
        wram_exec [hbr1.regs_mateBase, hbr1.regs_zeroP, hz1t0, hmu0]
        · refine WP.name fun z₂ hz₂ => ?_
          have hbz2 : z₂.Bounded w := by
            subst hz₂
            wram_bounded
            all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
          have hm2 : z₂.mem = x.mem := (by
            rw [hz₂]
            wram_simp : z₂.mem = z₁.mem).trans hz1m
          have hreg2 (i : Fin rNS) (hi : i.val ≤ 27) : z₂.regs i = x.regs i := by
            subst hz₂
            simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
            exact hz1r i hi
          obtain ⟨y, hy_ex, hyb, hyr, _, hym, hyG⟩ :=
            nsFreeToggle_of_eq true nsT0 (Or.inl rfl) hSpace hVal (u := u) hbr hG hu_vf hbz2
              hreg2 hm2 (hz₂.symm ▸ by wram_simp [hz1t0])
          refine WP.of_execWithin hy_ex fun _ => ?_
          have hMy : NSMateInv n mCap base handles mate y :=
            nsMateInv_of_mem (hyr nsMatchCnt (by decide))
              (fun a _ h2 => hym a (Or.inl (by omega))) hM
          exact ⟨mate, Function.update vfree u true, restP, Finset.Subset.refl _,
            by rw [hDeg u]; omega,
            hA.markFree hun hAdjDll hu_no_free hall_done hyb (fun i hi => hyr i (by omega))
              hyG hMy,
            NSFrame.of_reg_mem (fun i hi _ => hyr i hi)
              (fun v => hym _ (Or.inl (by have := v.isLt; omega)))
              (fun a h1 h2 => hym a (Or.inr (Or.inl (by omega)))) (nsMod_free hym),
            fun f hf => by
              by_cases h : f = u
              · exact Or.inl h
              · exact Or.inr (by simpa [h] using hf)⟩
      · have hbr1 := hA1.right.left
        have hM1 := hA1.right.right.right.right.right.left
        cases hmu1 : mate' u with
        | none => simp [hmu1] at hum_some
        | some w₁ =>
          wram_exec [hbr1.regs_mateBase, hbr1.regs_zeroP, ht0_1, hM1.mem_ne_zero_of_some hmu1]
          · intro hby
            have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) :
                (((z₁.set nsT6 (base + u.val)).set nsT1 (z₁.mem (base + u.val))).set nsT6 0).regs
                  i = z₁.regs i := by
              simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
            exact ⟨mate', vfree', restP', hsub, by rw [hDeg u]; omega,
              nsActiveInv_of_mem_eq hA1 hby (fun i hi => hreg_p i (by omega)) rfl,
              hFr1.trans (NSFrame.of_mem_eq hreg_p rfl), fun f hf => Or.inr (hvf_sub f hf)⟩
private theorem nsDelta_le_mCap {mEpoch mCap : ℕ} (hle : mEpoch ≤ 2 * mCap + 2) :
    Nat.sqrt (2 * mEpoch) + 1 ≤ 2 * mCap + 4 := by
  have hsq : Nat.sqrt (2 * mEpoch) ≤ 2 * mCap + 3 := by
    by_contra h
    have h1 : 2 * mCap + 4 ≤ Nat.sqrt (2 * mEpoch) := by omega
    have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * mEpoch))
    nlinarith
  omega

private theorem NSActiveInv.surrogateSwap {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u a₀ b₀ : Fin n} {restP : Finset (Fin n)} {x y : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (hma0 : mate a₀ = some b₀) (hb0_nr : b₀ ∉ restP)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hby : y.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = x.regs i)
    (hGy : NSGraphInv n mCap base handles vfree y)
    (hMy : NSMateInv n mCap base handles
      (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
      y) :
    NSActiveInv n mCap w base handles
      (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
      vfree (insert b₀ restP) y := by
  obtain ⟨_, hu_vf⟩ := nsActiveInv_insert_head hA
  obtain ⟨_, hbr, hdel, hle1, _, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  have hba0 := hM.mate_symm a₀ b₀ hma0
  have hb0_vf : vfree b₀ = false := by
    cases hv : vfree b₀ with
    | false => rfl
    | true =>
      have := ((hvf b₀).mp hv).left
      rw [hba0] at this
      cases this
  have ha0_vf : vfree a₀ = false := by
    cases hv : vfree a₀ with
    | false => rfl
    | true =>
      have := ((hvf a₀).mp hv).left
      rw [hma0] at this
      cases this
  refine nsActiveInv_mk hby hbr hdel hle1 hreg hGy hMy (fun v => ?_) (fun p hp => ?_) hlen1
    (fun c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2 => ?_)
  · by_cases hv1 : v = b₀
    · subst hv1
      simp [hb0_vf]
    · by_cases hv2 : v = a₀
      · subst hv2
        simp [hv1, ha0_vf]
      · by_cases hv3 : v = u
        · subst hv3
          simp [hv1, hv2, hu_vf]
        · simp only [Function.update_of_ne hv1, Function.update_of_ne hv2,
            Function.update_of_ne hv3]
          rw [hvf v]
          simp [hv1, hv3]
  · rcases Finset.mem_insert.mp hp with rfl | hpr
    · simp
    · have hp1 : p ≠ b₀ := fun e => hb0_nr (e ▸ hpr)
      have hp2 : p ≠ u := fun e => hun (e ▸ hpr)
      have hpm0 := hpm p (Finset.mem_insert_of_mem hpr)
      have hp3 : p ≠ a₀ := fun e => by rw [e, hma0] at hpm0; cases hpm0
      simp [hp1, hp2, hp3, hpm0]
  · by_cases hc1 : c = b₀
    · subst hc1
      simp at hcd
    · by_cases hc2 : c = a₀
      · subst hc2
        simp only [Function.update_of_ne hc1, Function.update_self, Option.some.injEq] at hcd
        subst hcd
        exact nsActive_no_len3_of_zero_free hu_no_free c fv fu hfv h2 hm2
      · by_cases hc3 : c = u
        · subst hc3
          exact nsActive_no_len3_of_zero_free hu_no_free d fu fv hfu h1 hm1
        · simp only [Function.update_of_ne hc1, Function.update_of_ne hc2,
            Function.update_of_ne hc3] at hcd
          exact hlen3 c d hcd fu fv hne hfu hfv h1 hm1 h2 hm2

private structure NSSurrScanInv (n mCap w base : ℕ)
    (adjLists : Fin n → List (Fin (2 * mCap))) (u : Fin n) (x : Data rNS)
    (rem : List (Fin (2 * mCap))) (z : Data rNS) : Prop where
  bnd : z.Bounded w
  mem : z.mem = x.mem
  regs : ∀ i : Fin rNS, i.val ≤ 27 → z.regs i = x.regs i
  t0 : z.regs nsT0 = u.val
  ind : IndList (nsAdjNextOf n mCap base x) (z.regs nsT1) rem
  sub : ∀ h ∈ rem, h ∈ adjLists u

private theorem nsSurrogateBody_swap_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u a₀ b₀ : Fin n} {h₀ : Fin (2 * mCap)} {rest : List (Fin (2 * mCap))}
    {restP : Finset (Fin n)} {x z : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ha0_ne : a₀ ≠ u) (hma0 : mate a₀ = some b₀) (hb0_nr : b₀ ∉ restP)
    (hto0 : nsHeToOf n mCap base x h₀ = a₀.val)
    (hedge_ua : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm))
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hlt_d : nsDegOf n base x b₀ < x.regs nsDelta)
    (hS : NSSurrScanInv n mCap w base adjLists u x (h₀ :: rest) z) :
    ∃ z₁, ExecWithin w nsSurrogateBody z z₁ 22 ∧ z₁.regs nsT1 = 0 ∧ z₁.regs nsT0 = b₀.val ∧
      NSBaseRegs n mCap base z₁ ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
        vfree (insert b₀ restP) z₁ ∧ NSFrame n mCap base x z₁ := by
  obtain ⟨hu_mate, _⟩ := nsActiveInv_insert_head hA
  have ⟨_, hbr, _, _, hG, hM, _, _, _, _⟩ := hA
  have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
  obtain ⟨ht1_eq, _, _⟩ := hS.ind.cons_inv
  have hh0_lt := h₀.isLt
  have ha0_lt := a₀.isLt
  have hb0_lt := b₀.isLt
  have hu_lt := u.isLt
  have hba0 := hM.mate_symm a₀ b₀ hma0
  have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
    rw [hS.mem]
    have := hM.mate_eq a₀
    rw [hma0] at this
    exact this
  have hdz_b0 : z.mem (base + n + b₀.val) = nsDegOf n base x b₀ := congrFun hS.mem _
  have hdel_z : z.regs nsDelta = x.regs nsDelta := hS.regs nsDelta (by decide)
  refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
  wram_exec [nsSurrogateBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
    hbrz.regs_degBase, hbrz.regs_zeroP, ht1_eq, hS.t0,
    show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from (congrFun hS.mem _).trans hto0,
    hma0_m, hdz_b0, hdel_z, hlt_d]
  · intro hby
    have hreg_p (i : Fin rNS) (hi : i.val ≤ 27) :
        ((((((((((((((((((z.set nsT5 h₀.val).set nsT6 (base + 5 * n + 2 * mCap + h₀.val)).set
          nsT2 a₀.val).set nsT6 (base + a₀.val)).set nsT3 (b₀.val + 1)).set nsT3 b₀.val).set
          nsT6 (base + n + b₀.val)).set nsT4 (nsDegOf n base x b₀)).set
          nsT6 (base + u.val)).set nsT7 (a₀.val + 1)).write (base + u.val) (a₀.val + 1)).set
          nsT6 (base + a₀.val)).set nsT7 (u.val + 1)).write (base + a₀.val) (u.val + 1)).set
          nsT6 (base + b₀.val)).write (base + b₀.val) 0).set nsT0 b₀.val).set nsT1 0).regs i =
          x.regs i := by
      simp (disch := first | decide | omega) only [Data.write_regs, nsSet_regs_of_gt]
      exact hS.regs i hi
    have hbr1 : NSBaseRegs n mCap base _ := nsBaseRegs_of_eq hbr (fun i hi => hreg_p i (by omega))
    have hab_ne : a₀ ≠ b₀ := fun e => hM.mate_irrefl a₀ (e ▸ hma0)
    have hub_ne : u ≠ b₀ := fun e => by subst e; rw [hba0] at hu_mate; cases hu_mate
    have hne1 := Fin.val_ne_of_ne ha0_ne
    have hne2 := Fin.val_ne_of_ne hab_ne
    have hne3 := Fin.val_ne_of_ne hub_ne
    have hM1 := nsSwap_mateInv ha0_ne.symm hu_mate hma0 hedge_ua hM
      (hreg_p nsMatchCnt (by decide)) (by wram_simp) (by wram_simp) (by wram_simp)
      (fun v hv1 hv2 hv3 => by
        have := Fin.val_ne_of_ne hv1
        have := Fin.val_ne_of_ne hv2
        have := Fin.val_ne_of_ne hv3
        wram_simp [hS.mem])
    have hG1 := nsGraphInv_of_mem (hreg_p nsMCur (by decide))
      (fun a ha _ => by wram_simp [hS.mem]) hG
    exact ⟨by omega, by wram_simp, by wram_simp, hbr1,
      hA.surrogateSwap hun hma0 hb0_nr hu_no_free hby (fun i hi => hreg_p i (by omega)) hG1 hM1,
      NSFrame.of_reg_mem (fun i hi _ => hreg_p i hi)
        (fun v => by simp only [nsDegOf]; wram_simp [hS.mem])
        (fun a h1 _ => by wram_simp [hS.mem])
        (fun a ha => by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          wram_simp [hS.mem])⟩

private theorem nsSurrogateLoop_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hall_m : ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
      w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome)
    (fuel : ℕ) (rem : List (Fin (2 * mCap))) (z : Data rNS)
    (hS : NSSurrScanInv n mCap w base adjLists u x rem z)
    (hex : ∃ h ∈ rem.take fuel, ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧
      w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
      mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta) :
    ∃ z₁ a₀ b₀, ExecWithin w (.loop (.lt nsZeroP nsT1) nsSurrogateBody) z z₁ (16 * fuel + 10) ∧
      mate a₀ = some b₀ ∧ nsDegOf n base x b₀ < x.regs nsDelta ∧
      z₁.regs nsT0 = b₀.val ∧ b₀ ∉ restP ∧ NSActiveInv n mCap w base handles
        (Function.update (Function.update (Function.update mate u (some a₀)) a₀ (some u)) b₀ none)
        vfree (insert b₀ restP) z₁ ∧ NSFrame n mCap base x z₁ := by
  have ⟨_, hbr, _, _, hG, hM, _, hpm, _, _⟩ := hA
  induction fuel generalizing rem z with
  | zero =>
    obtain ⟨_, hm, _⟩ := hex
    simp at hm
  | succ k ih =>
    cases rem with
    | nil =>
      obtain ⟨_, hm, _⟩ := hex
      simp at hm
    | cons h₀ rest =>
      have hbrz : NSBaseRegs n mCap base z :=
        nsBaseRegs_of_eq hbr (fun i hi => hS.regs i (by omega))
      obtain ⟨ht1_eq, _, hind_r⟩ := hS.ind.cons_inv
      have hh0_lt := h₀.isLt
      have hh0_in : h₀ ∈ adjLists u := hS.sub h₀ (List.mem_cons_self ..)
      have hown0 : nsAdjOwner handles h₀ = some u := (hAdjDll.mem_iff u h₀).mp hh0_in
      obtain ⟨e₀, a₀, hopt0, ha0_def, ha0_ne, hto0, _, _⟩ := nsHeTo_of_adjOwner hG hown0
      have ha0_lt := a₀.isLt
      have hms := hall_m h₀ hh0_in e₀ a₀ hopt0 ha0_def
      cases hma0 : mate a₀ with
      | none => simp [hma0] at hms
      | some b₀ =>
        have hb0_lt := b₀.isLt
        have hba0 := hM.mate_symm a₀ b₀ hma0
        have hb0_nr : b₀ ∉ restP := fun h => by
          have := hpm b₀ (Finset.mem_insert_of_mem h)
          rw [hba0] at this
          cases this
        have hcond : (Cond.lt nsZeroP nsT1).Holds z := by
          simp [Cond.holds_lt, hbrz.regs_zeroP, ht1_eq]
        by_cases hlt_d : nsDegOf n base x b₀ < x.regs nsDelta
        · have hedge_ua :
              ∃ eid, handles eid = some (UndirectedEdge.mkUnordered u a₀ ha0_ne.symm) := by
            refine ⟨⟨h₀.val / 2, by omega⟩, hopt0.trans (congrArg some ?_)⟩
            rw [← UndirectedEdge.mkUnordered_symm ha0_ne]
            exact nsAdjOwner_mkUnordered hopt0 hown0 ha0_def ha0_ne
          obtain ⟨z₁, hz₁_ex, hzt1, hzt0', hbr1, hA1, hFr1⟩ :=
            nsSurrogateBody_swap_step hSpace hVal hA hun ha0_ne hma0 hb0_nr hto0 hedge_ua
              hu_no_free hlt_d hS
          have hexit : ExecWithin w (.loop (.lt nsZeroP nsT1) nsSurrogateBody) z₁ z₁ 2 :=
            .loop_exit (by simp [Cond.holds_lt, hbr1.regs_zeroP, hzt1])
          exact ⟨z₁, a₀, b₀, (ExecWithin.loop_iter hcond hz₁_ex hexit).mono (by omega),
            hma0, hlt_d, hzt0', hb0_nr, hA1, hFr1⟩
        · have hex_rest : ∃ h ∈ rest.take k, ∃ e w b, handles ⟨h.val / 2, by omega⟩ = some e ∧
              w = (if h.val % 2 = 0 then e.hi else e.lo) ∧
              mate w = some b ∧ nsDegOf n base x b < x.regs nsDelta := by
            obtain ⟨h, hm, e, w, b, ho, hw, hmw, hlt⟩ := hex
            simp only [List.take_succ_cons, List.mem_cons] at hm
            rcases hm with rfl | hmr
            · rw [hopt0, Option.some.injEq] at ho
              subst ho
              rw [← ha0_def] at hw
              subst hw
              rw [hma0, Option.some.injEq] at hmw
              subst hmw
              exact absurd hlt hlt_d
            · exact ⟨h, hmr, e, w, b, ho, hw, hmw, hlt⟩
          have hma0_m : z.mem (base + a₀.val) = b₀.val + 1 := by
            rw [hS.mem]
            have := hM.mate_eq a₀
            rw [hma0] at this
            exact this
          have hstep : ∃ z₁, ExecWithin w nsSurrogateBody z z₁ 14 ∧
              NSSurrScanInv n mCap w base adjLists u x rest z₁ := by
            refine WP.exists_execWithin (WP.bounded hS.bnd ?_)
            wram_exec [nsSurrogateBody, hbrz.regs_oneP, hbrz.regs_heToBase, hbrz.regs_mateBase,
              hbrz.regs_degBase, hbrz.regs_adjNextBase, ht1_eq,
              show z.mem (base + 5 * n + 2 * mCap + h₀.val) = a₀.val from
                (congrFun hS.mem _).trans hto0,
              hma0_m, (congrFun hS.mem _ : z.mem (base + n + b₀.val) = nsDegOf n base x b₀),
              hS.regs nsDelta (by decide),
              show ¬ x.mem (base + n + b₀.val) < x.regs nsDelta from hlt_d]
            · intro hby
              exact ⟨by omega, hby, hS.mem, fun i hi => by
                  simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
                  exact hS.regs i hi,
                by wram_simp [hS.t0],
                by
                  wram_simp [hS.mem, nsAdjNextOf]
                  exact hind_r,
                fun h hh => hS.sub h (List.mem_cons_of_mem h₀ hh)⟩
          obtain ⟨z₁, hz₁_ex, hI₁⟩ := hstep
          obtain ⟨z₂, a₁, b₁, hz₂_ex, rest2⟩ := ih rest z₁ hI₁ hex_rest
          exact ⟨z₂, a₁, b₁, (ExecWithin.loop_iter hcond hz₁_ex hz₂_ex).mono (by omega), rest2⟩

private theorem nsSettle_neighbors_matched {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {adjLists : Fin n → List (Fin (2 * mCap))}
    {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x)
    (hvf : ∀ v, vfree v = true ↔ mate v = none ∧ v ∉ insert u restP)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjLists)
    (hu_no_free : ∀ (f : Fin n) (hne : f ≠ u), vfree f = true →
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered f u hne))
    (hNoPendAdj : ∀ p ∈ restP, ∀ hne : p ≠ u,
      ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered p u hne)) :
    ∀ h ∈ adjLists u, ∀ e w, handles ⟨h.val / 2, by omega⟩ = some e →
      w = (if h.val % 2 = 0 then e.hi else e.lo) → (mate w).isSome := by
  intro h hh e w hopt hw
  have ho : nsAdjOwner handles h = some u := (hAdjDll.mem_iff u h).mp hh
  obtain ⟨e', w', ho', hw', hw_ne, _, _, _⟩ := nsHeTo_of_adjOwner hG ho
  rw [hopt, Option.some.injEq] at ho'
  subst ho'
  rw [← hw'] at hw
  subst hw
  have hedge_wu : ∃ eid, handles eid = some (UndirectedEdge.mkUnordered w u hw_ne) :=
    ⟨⟨h.val / 2, by omega⟩, hopt.trans (congrArg some (nsAdjOwner_mkUnordered hopt ho hw' hw_ne))⟩
  cases hmw : mate w with
  | some _ => rfl
  | none =>
    exfalso
    by_cases hwr : w ∈ restP
    · exact hNoPendAdj w hwr hw_ne hedge_wu
    · exact hu_no_free w hw_ne ((hvf w).mpr ⟨hmw, by simp [hw_ne, hwr]⟩) hedge_wu

private theorem nsSettle_post_of_low {n mCap w base degB : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {mate mate' : Fin n → Option (Fin n)} {vfree vfree' : Fin n → Bool}
    {u v : Fin n} {restP restP' : Finset (Fin n)} {x y : Data rNS} {t : ℕ}
    (hvf : ∀ v, vfree v = true ↔ mate v = none ∧ v ∉ insert u restP)
    (hsub : restP' ⊆ restP) (ht : t ≤ 95 * x.regs nsDelta + 28 * degB + 125)
    (hAy : NSActiveInv n mCap w base handles mate' vfree' restP' y)
    (hFr : NSFrame n mCap base x y) (hvnr : v ∉ restP)
    (hdv : nsDegOf n base x v ≤ 2 * x.regs nsDelta)
    (hvf_y : ∀ f, vfree' f = true → f = v ∨ vfree f = true) :
    ∃ m' vf' rp', rp' ⊆ restP ∧ t ≤ 95 * x.regs nsDelta + 28 * degB + 125 ∧
      NSActiveInv n mCap w base handles m' vf' rp' y ∧ NSFrame n mCap base x y ∧
      (∀ f, vf' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
      (∀ p ∈ restP, vf' p = false) := by
  refine ⟨mate', vfree', restP', hsub, ht, hAy, hFr, fun f hf => ?_, fun p hp => ?_⟩
  · rcases hvf_y f hf with rfl | hvf_old
    · exact Or.inr (by
        rw [hFr.deg_eq f, hFr.delta_eq]
        exact hdv)
    · exact Or.inl hvf_old
  · cases hvp : vfree' p with
    | false => rfl
    | true =>
      rcases hvf_y p hvp with rfl | hvf_old
      · exact absurd hp hvnr
      · exact absurd (Finset.mem_insert_of_mem hp) ((hvf p).mp hvf_old).right

private theorem nsSettleCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {restP : Finset (Fin n)} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree (insert u restP) x)
    (hun : u ∉ restP) (ht0 : x.regs nsT0 = u.val) (hME_le : x.regs nsMEpoch ≤ 2 * mCap + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hNoPendAdj : ∀ p ∈ restP, ∀ hne : p ≠ u,
    ¬∃ eid, handles eid = some (UndirectedEdge.mkUnordered p u hne)) :
    ∃ y mate' vfree' restP', restP' ⊆ restP ∧
    ExecWithin w nsSettleCode x y (95 * x.regs nsDelta + 28 * degB + 125) ∧
    NSActiveInv n mCap w base handles mate' vfree' restP' y ∧ NSFrame n mCap base x y ∧
    (∀ f, vfree' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
    (∀ p ∈ restP, vfree' p = false) := by
  let Q (y : Data rNS) (t : ℕ) : Prop :=
    ∃ mate' vfree' restP', restP' ⊆ restP ∧ t ≤ 95 * x.regs nsDelta + 28 * degB + 125 ∧
      NSActiveInv n mCap w base handles mate' vfree' restP' y ∧ NSFrame n mCap base x y ∧
      (∀ f, vfree' f = true → vfree f = true ∨ nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
      (∀ p ∈ restP, vfree' p = false)
  suffices hwp : WP w nsSettleCode x Q by
    obtain ⟨y, t, he, m', vf', rp', hsub, ht, rest⟩ := hwp
    exact ⟨y, m', vf', rp', hsub, he.mono ht, rest⟩
  have ⟨hb, hbr, hdel, hle1, hG, hM, hvf, _, _, _⟩ := hA
  have hu_lt := u.isLt
  have hdel_le : x.regs nsDelta ≤ 2 * mCap + 4 := hdel ▸ nsDelta_le_mCap hME_le
  by_cases hfh_pos : 0 < nsFreeHeadOf n base x u
  · refine WP.bounded hb ?_
    wram_exec [nsSettleCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, ht0,
      show 0 < x.mem (base + 3 * n + u.val) from hfh_pos]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
      have hreg0 (i : Fin rNS) (hi : i.val ≤ 27) : z₀.regs i = x.regs i := by
        subst hz₀
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      have hm0 : z₀.mem = x.mem := by
        rw [hz₀]
        wram_simp
      obtain ⟨y, m', vf', hy_ex, hAy, hFr, hvf_y⟩ :=
        nsSettleLow_posFree_exec hSpace hVal
          (nsActiveInv_of_mem_eq hA hbz0 (fun i hi => hreg0 i (by omega)) hm0)
          hun (hz₀.symm ▸ by wram_simp [ht0])
          (fun f hf => (congrFun hm0 _).trans_le (hFreeDeg f hf))
          (by simpa [nsFreeHeadOf, hm0] using hfh_pos)
      refine WP.of_execWithin hy_ex fun _ =>
        ⟨m', vf', restP, Finset.Subset.refl _, by omega, hAy,
          (NSFrame.of_mem_eq hreg0 hm0).trans hFr, fun f hf => Or.inl (hvf_y f hf),
          fun p hp => by
            cases hvp : vf' p with
            | false => rfl
            | true => exact absurd (Finset.mem_insert_of_mem hp) ((hvf p).mp (hvf_y p hvp)).right⟩
  · have hfh0 : nsFreeHeadOf n base x u = 0 := by omega
    have hu_no_free := (nsFreeHead_zero_iff hG u).mp hfh0
    by_cases hhigh : x.regs nsDelta + x.regs nsDelta < nsDegOf n base x u
    · obtain ⟨adjLists, hAdjDll, hDeg⟩ := hG.adj_dll
      have hall_m := nsSettle_neighbors_matched hG hvf hAdjDll hu_no_free hNoPendAdj
      have hex_low := nsMarkov_low_deg hG hM hAdjDll hDeg hdel hle1 (by omega) hall_m
      refine WP.bounded hb ?_
      wram_exec [nsSettleCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_degBase,
        hbr.regs_adjHeadBase, ht0, show x.mem (base + 3 * n + u.val) = 0 from hfh0,
        show x.regs nsDelta + x.regs nsDelta < x.mem (base + n + u.val) from hhigh]
      · refine WP.name fun z₀ hz₀ => ?_
        have hbz0 : z₀.Bounded w := by
          subst hz₀
          wram_bounded
          all_goals first | exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
                          | exact hVal.of_le (by omega)
        have hI0 : NSSurrScanInv n mCap w base adjLists u x (adjLists u) z₀ := by
          subst hz₀
          exact ⟨hbz0, rfl, fun i hi => by
              simp (disch := first | decide | omega) only [nsSet_regs_of_gt],
            by wram_simp [ht0],
            by
              wram_simp [nsAdjHeadOf]
              exact hAdjDll.ind u,
            fun _ h => h⟩
        obtain ⟨z₁, _, b₀, hz₁_ex, _, hb0_deg, hz1_t0, hb0_nr, hA1, hFr1⟩ :=
          nsSurrogateLoop_exec hSpace hVal hA hun hAdjDll hu_no_free hall_m
            (2 * x.regs nsDelta + 1) (adjLists u) z₀ hI0 hex_low
        obtain ⟨y, mate', vfree', restP', hsub, hy_ex, hAy, hFr2, hvf_y⟩ :=
          nsSettleLowCode_exec hSpace hVal hA1 hb0_nr hz1_t0
            (fun f hf => (hFr1.deg_eq f).symm ▸ hFreeDeg f hf)
        have hdb := hFr1.deg_eq b₀
        exact WP.of_execWithin hz₁_ex (WP.of_execWithin hy_ex fun _ => nsSettle_post_of_low hvf
          hsub (by omega) hAy (hFr1.trans hFr2) hb0_nr (by omega) hvf_y)
    · refine WP.bounded hb ?_
      wram_exec [nsSettleCode, hbr.regs_freeHeadBase, hbr.regs_zeroP, hbr.regs_degBase, ht0,
        show x.mem (base + 3 * n + u.val) = 0 from hfh0,
        show ¬ x.regs nsDelta + x.regs nsDelta < x.mem (base + n + u.val) from hhigh]
      · refine WP.name fun z₀ hz₀ => ?_
        obtain ⟨hbz0, hm0, hreg0⟩ := nsScratch5_props hb
          (hSpace.of_le (by unfold neimanSolomonSpace; omega)) (hVal.of_le (by omega))
          (hSpace.of_le (by unfold neimanSolomonSpace; omega)) (hb.right _)
          (hVal.of_le (by omega)) hz₀
        have hd0 : nsDegOf n base z₀ u = nsDegOf n base x u := congrFun hm0 _
        obtain ⟨y, mate', vfree', restP', hsub, hy_ex, hAy, hFr2, hvf_y⟩ :=
          nsSettleLowCode_exec hSpace hVal
            (nsActiveInv_of_mem_eq hA hbz0 (fun i hi => hreg0 i (by omega)) hm0)
            hun ((hreg0 nsT0 (by decide)).trans ht0)
            (fun f hf => (congrFun hm0 _).trans_le (hFreeDeg f hf))
        have hdu_le : nsDegOf n base z₀ u ≤ 2 * x.regs nsDelta := by
          rw [hd0]
          omega
        exact WP.of_execWithin hy_ex fun _ => nsSettle_post_of_low hvf hsub (by omega)
          hAy ((NSFrame.of_mem_eq (fun i hi => hreg0 i (by omega)) hm0).trans hFr2)
          hun (by omega) hvf_y
private def nsViolSum {n : ℕ} (deg : Fin n → ℕ) (delta : ℕ) (vfree : Fin n → Bool) : ℕ :=
  ∑ v ∈ Finset.univ.filter fun v : Fin n => vfree v = true ∧ 2 * delta < deg v, deg v
private theorem nsViolSum_le_sum_deg {n : ℕ} (deg : Fin n → ℕ) (delta : ℕ) (vfree : Fin n → Bool) :
    nsViolSum deg delta vfree ≤ ∑ v : Fin n, deg v :=
  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private theorem NSActiveInv.markPending {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {x z₁ : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x) (hvu : vfree u = true)
    (hb1 : z₁.Bounded w) (hreg : ∀ i : Fin rNS, i.val ≤ 21 → z₁.regs i = x.regs i)
    (hG1 : NSGraphInv n mCap base handles (Function.update vfree u false) z₁)
    (hM1 : NSMateInv n mCap base handles mate z₁) :
    NSActiveInv n mCap w base handles mate (Function.update vfree u false) (insert u ∅) z₁ := by
  obtain ⟨_, hbr, hdel, hle1, _, _, hvf, _, hlen1, hlen3⟩ := hA
  have hu_mate : mate u = none := ((hvf u).mp hvu).left
  have hsub : ∀ f, Function.update vfree u false f = true → vfree f = true := fun f hf => by
    by_cases h : f = u
    · subst h
      simp at hf
    · simpa [h] using hf
  refine nsActiveInv_mk hb1 hbr hdel hle1 hreg hG1 hM1 (fun v => ?_)
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hu_mate)
    (fun a b hab ha hb => hlen1 a b hab (hsub a ha) (hsub b hb))
    (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
      hlen3 a b hab fu fv hne (hsub fu hfu) (hsub fv hfv) h1 hm1 h2 hm2)
  by_cases hv : v = u
  · subst hv
    simp
  · simp only [Function.update_of_ne hv, Finset.mem_insert, Finset.notMem_empty,
      or_false, hv, not_false_eq_true, and_true]
    rw [hvf v]
    simp

private theorem nsViolSum_drop_of_settle {n mCap base : ℕ} {vfree vfree' : Fin n → Bool}
    {u : Fin n} {x y : Data rNS} (hFr : NSFrame n mCap base x y)
    (hvu : vfree u = true) (hgt : 2 * x.regs nsDelta < nsDegOf n base x u)
    (hviol_sub : ∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f →
      vfree f = true ∧ f ≠ u) :
    nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' + nsDegOf n base x u ≤
      nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree := by
  let Sx := Finset.univ.filter fun v : Fin n =>
    vfree v = true ∧ 2 * x.regs nsDelta < nsDegOf n base x v
  let Sy := Finset.univ.filter fun v : Fin n =>
    vfree' v = true ∧ 2 * y.regs nsDelta < nsDegOf n base y v
  have huSx : u ∈ Sx := by simp [Sx, hvu, hgt]
  have hsubS : Sy ⊆ Sx.erase u := fun f hf => by
    simp only [Sy, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hf ⊢
    obtain ⟨h1, h2⟩ := hviol_sub f hf.left hf.right
    exact ⟨h2, h1, by rw [← hFr.delta_eq, ← hFr.deg_eq f]; exact hf.right⟩
  calc nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' + nsDegOf n base x u
      = (∑ v ∈ Sy, nsDegOf n base x v) + nsDegOf n base x u := by
        congr 1
        exact Finset.sum_congr rfl fun v _ => hFr.deg_eq v
    _ ≤ (∑ v ∈ Sx.erase u, nsDegOf n base x v) + nsDegOf n base x u :=
        Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubS) _
    _ = ∑ v ∈ Sx, nsDegOf n base x v := Finset.sum_erase_add Sx _ huSx

private theorem nsCheckFreeVertCode_exec {n mCap w base degB : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {u : Fin n} {x : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (ht0 : x.regs nsT0 = u.val) (hME_le : x.regs nsMEpoch ≤ 2 * mCap + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ degB)
    (hDegB_ge : 2 * x.regs nsDelta ≤ degB) (hDegB_le : degB ≤ 4 * x.regs nsDelta + 2) :
    ∃ y mate' vfree' t, ExecWithin w nsCheckFreeVertCode x y t ∧
    NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧ NSFrame n mCap base x y ∧
    (∀ f, vfree' f = true → nsDegOf n base y f ≤ degB) ∧
    (∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f → vfree f = true ∧ f ≠ u) ∧
    t + 360 * nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' ≤
    360 * nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree + 16 := by
  let Q (y : Data rNS) (t : ℕ) : Prop :=
    ∃ mate' vfree', NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧ NSFrame n mCap base x y ∧
      (∀ f, vfree' f = true → nsDegOf n base y f ≤ degB) ∧
      (∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f → vfree f = true ∧ f ≠ u) ∧
      t + 360 * nsViolSum (nsDegOf n base y) (y.regs nsDelta) vfree' ≤
        360 * nsViolSum (nsDegOf n base x) (x.regs nsDelta) vfree + 16
  suffices hwp : WP w nsCheckFreeVertCode x Q by
    obtain ⟨y, t, he, m', vf', rest⟩ := hwp
    exact ⟨y, m', vf', t, he, rest⟩
  have ⟨hb, hbr, hdel, _, hG, hM, _, _, _, _⟩ := hA
  have hu_lt := u.isLt
  have hdel_le : x.regs nsDelta ≤ 2 * mCap + 4 := hdel ▸ nsDelta_le_mCap hME_le
  have hvf_u_mem : x.mem (base + 4 * n + u.val) = if vfree u then 0 else 1 := hG.vfree_eq u
  have hno_chg : ∀ (y : Data rNS) (t : ℕ), t ≤ 16 → y.Bounded w → y.mem = x.mem →
      (∀ i : Fin rNS, i.val ≤ 27 → y.regs i = x.regs i) →
      (vfree u = false ∨ nsDegOf n base x u ≤ 2 * x.regs nsDelta) → Q y t :=
      fun y t ht hby hym hyr hok => by
    have hd_eq : nsDegOf n base y = nsDegOf n base x := funext fun v => congrFun hym _
    refine ⟨mate, vfree, nsActiveInv_of_mem_eq hA hby (fun i hi => hyr i (by omega)) hym,
      NSFrame.of_mem_eq hyr hym, fun f hf => congrFun hd_eq f ▸ hFreeDeg f hf,
      fun f hf hgt => ⟨hf, fun e => by
        subst e
        rw [hyr nsDelta (by decide), hd_eq] at hgt
        rcases hok with h | h
        · rw [h] at hf
          cases hf
        · omega⟩,
      by
        rw [hd_eq, hyr nsDelta (by decide)]
        omega⟩
  refine WP.bounded hb ?_
  cases hvu : vfree u with
  | false =>
    rw [hvu] at hvf_u_mem
    simp only [Bool.false_eq_true, ↓reduceIte] at hvf_u_mem
    wram_exec [nsCheckFreeVertCode, hbr.regs_vFreeBase, hbr.regs_zeroP, ht0, hvf_u_mem]
    · exact fun hby => hno_chg _ _ (by omega) hby rfl
        (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt]) (Or.inl hvu)
  | true =>
    rw [hvu] at hvf_u_mem
    simp only [↓reduceIte] at hvf_u_mem
    by_cases hgt : x.regs nsDelta + x.regs nsDelta < nsDegOf n base x u
    · wram_exec [nsCheckFreeVertCode, hbr.regs_vFreeBase, hbr.regs_zeroP, hbr.regs_degBase, ht0,
        hvf_u_mem, show x.regs nsDelta + x.regs nsDelta < x.mem (base + n + u.val) from hgt]
      · refine WP.name fun z₀ hz₀ => ?_
        obtain ⟨hbz0, hm0, hreg0⟩ := nsScratch5_props hb
          (hSpace.of_le (by unfold neimanSolomonSpace; omega)) (hVal.of_le (by omega))
          (hSpace.of_le (by unfold neimanSolomonSpace; omega)) (hb.right _)
          (hVal.of_le (by omega)) hz₀
        have ht0_0 : z₀.regs nsT0 = u.val := (hreg0 nsT0 (by decide)).trans ht0
        obtain ⟨z₁, h1_ex, h1_b, h1_r, h1_rt, h1_m, h1_G⟩ :=
          nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := u) hbr hG hvu hbz0
            (fun i hi => hreg0 i (by omega)) hm0 ht0_0
        have hA1 := hA.markPending hvu h1_b (fun i hi => h1_r i (by omega)) h1_G
          (nsMateInv_of_mem (h1_r nsMatchCnt (by decide))
            (fun a _ h2 => h1_m a (Or.inl (by omega))) hM)
        obtain ⟨y, mate', vfree', restP', hsub, h2_ex, hAy, hFr2, hvf_y, _⟩ :=
          nsSettleCode_exec hSpace hVal (degB := degB) hA1 (by simp)
            ((h1_rt nsT0 (Or.inl rfl)).trans ht0_0)
            ((h1_r nsMEpoch (by decide)).symm ▸ hME_le)
            (fun f hf => (h1_m _ (Or.inl (by have := f.isLt; omega))).trans_le
              (hFreeDeg f (nsUpdate_false_true hf).left))
            (fun p hp => absurd hp (Finset.notMem_empty p))
        have hrp : restP' = ∅ := Finset.subset_empty.mp hsub
        subst hrp
        refine WP.of_execWithin h1_ex (WP.of_execWithin h2_ex fun _ => ?_)
        have hFr := (NSFrame.of_reg_mem (fun i hi _ => h1_r i hi)
          (fun v => h1_m _ (Or.inl (by have := v.isLt; omega)))
          (fun a h1 h2 => h1_m a (Or.inr (Or.inl (by omega)))) (nsMod_free h1_m)).trans hFr2
        have hviol_sub : ∀ f, vfree' f = true → 2 * y.regs nsDelta < nsDegOf n base y f →
            vfree f = true ∧ f ≠ u := fun f hf hgtf =>
          (hvf_y f hf).elim nsUpdate_false_true (fun hle => by omega)
        have hviol_drop := nsViolSum_drop_of_settle hFr hvu (by omega) hviol_sub
        have hdl1 : z₁.regs nsDelta = x.regs nsDelta := h1_r nsDelta (by decide)
        refine ⟨mate', vfree', hAy, hFr, fun f hf =>
            (hvf_y f hf).elim (fun h1 => hFr.deg_eq f ▸ hFreeDeg f (nsUpdate_false_true h1).left)
              (fun hle => by
                rw [hFr.delta_eq] at hle
                omega),
          hviol_sub, ?_⟩
        have hdel_pos : 1 ≤ x.regs nsDelta := by omega
        rw [hdl1]
        have h1 := Nat.mul_le_mul_left 360 hviol_drop
        rw [Nat.mul_add] at h1
        omega
    · wram_exec [nsCheckFreeVertCode, hbr.regs_vFreeBase, hbr.regs_zeroP, hbr.regs_degBase, ht0,
        hvf_u_mem, show ¬ x.regs nsDelta + x.regs nsDelta < x.mem (base + n + u.val) from hgt]
      · exact fun hby => hno_chg _ _ (by omega) hby rfl
          (fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt])
          (Or.inr (by omega))

private structure NSShrinkLoopInv (n mCap w base : ℕ)
    (handles : Fin mCap → Option (UndirectedEdge n)) {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base handles vfree x)
    (k : ℕ) (mk : Fin n → Option (Fin n)) (vfk : Fin n → Bool) (z : Data rNS) : Prop where
  le_m : k ≤ x.regs nsMCur
  arg1 : z.regs nsArg1 = k
  mCur : z.regs nsMCur = x.regs nsMCur
  mEpoch : z.regs nsMEpoch = x.regs nsMCur
  delta : z.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1
  deg_eq : ∀ v : Fin n, nsDegOf n base z v = nsDegOf n base x v
  act_eq : ∀ i < x.regs nsMCur, nsActOf n base z i = nsActOf n base x i
  heTo_eq : ∀ h : Fin (2 * mCap), nsHeToOf n mCap base z h = nsHeToOf n mCap base x h
  mod : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z.mem
  active : NSActiveInv n mCap w base handles mk vfk ∅ z
  freeDeg : ∀ f, vfk f = true → nsDegOf n base z f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2
  done : ∀ (i : ℕ), i < k → ∀ (hm : i < x.regs nsMCur),
    let eid : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hm⟩
    ∀ e, handles eid = some e →
      (vfk e.lo = true → nsDegOf n base z e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
      (vfk e.hi = true → nsDegOf n base z e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))

private theorem nsShrinkCheckEndpt_step {n mCap w base m : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)}
    {mk' : Fin n → Option (Fin n)} {vf' : Fin n → Bool} {z' z_w : Data rNS} (u' : Fin n)
    (hm_le : m ≤ mCap) (hA' : NSActiveInv n mCap w base handles mk' vf' ∅ z')
    (hme' : z'.regs nsMEpoch = m) (hdl' : z'.regs nsDelta = Nat.sqrt (2 * m) + 1)
    (hfd' : ∀ f, vf' f = true → nsDegOf n base z' f ≤ 4 * (Nat.sqrt (2 * m) + 1) + 2)
    (hbw : z_w.Bounded w) (hrw : ∀ i : Fin rNS, i.val ≤ 22 → z_w.regs i = z'.regs i)
    (hmw : z_w.mem = z'.mem) (ht0w : z_w.regs nsT0 = u'.val) :
    ∃ z_out m_out vf_out t_c, ExecWithin w nsCheckFreeVertCode z_w z_out t_c ∧
      NSActiveInv n mCap w base handles m_out vf_out ∅ z_out ∧
      NSFrame n mCap base z_w z_out ∧
      (∀ f, vf_out f = true → nsDegOf n base z_out f ≤ 4 * (Nat.sqrt (2 * m) + 1) + 2) ∧
      (∀ f, vf_out f = true → 2 * z_out.regs nsDelta < nsDegOf n base z_out f →
        vf' f = true ∧ f ≠ u') ∧
      t_c + 360 * nsViolSum (nsDegOf n base z_out) (Nat.sqrt (2 * m) + 1) vf_out ≤
        360 * nsViolSum (nsDegOf n base z') (Nat.sqrt (2 * m) + 1) vf' + 16 := by
  let delNew := Nat.sqrt (2 * m) + 1
  obtain ⟨z_out, m_out, vf_out, t_c, hex, hAo, hFro, hfdo, hsubo, hpoto⟩ :=
    nsCheckFreeVertCode_exec hSpace hVal (degB := 4 * delNew + 2) (u := u')
      (nsActiveInv_of_mem_eq hA' hbw hrw hmw) ht0w
      (by rw [hrw nsMEpoch (by decide), hme']; omega)
      (fun f hf => by
        change z_w.mem (base + n + f.val) ≤ 4 * delNew + 2
        rw [hmw]
        exact hfd' f hf)
      (by rw [hrw nsDelta (by decide), hdl']; dsimp only [delNew]; omega)
      (by rw [hrw nsDelta (by decide), hdl'])
  have hdw : z_w.regs nsDelta = delNew := (hrw nsDelta (by decide)).trans hdl'
  have hdegw : nsDegOf n base z_w = nsDegOf n base z' := funext fun _ => congrFun hmw _
  rw [hFro.delta_eq, hdw, hdegw] at hpoto
  exact ⟨z_out, m_out, vf_out, t_c, hex, hAo, hFro, hfdo, hsubo, hpoto⟩

private theorem nsShrinkRebuild_done_step {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfk vf₂ vf₃ : Fin n → Bool}
    {x z z₂ z₃ : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {e₀ : UndirectedEdge n} (hkm : k < x.regs nsMCur)
    (hopt : handles ⟨nsActOf n base x k, hG.act_lt k hkm⟩ = some e₀)
    (hdl2 : z₂.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdl_y : z₃.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdegz : ∀ v : Fin n, nsDegOf n base z v = nsDegOf n base x v)
    (hdeg32 : ∀ v : Fin n, nsDegOf n base z₃ v = nsDegOf n base z₂ v)
    (hdeg_y : ∀ v : Fin n, nsDegOf n base z₃ v = nsDegOf n base x v)
    (hsub2 : ∀ f, vf₂ f = true → 2 * z₂.regs nsDelta < nsDegOf n base z₂ f →
      vfk f = true ∧ f ≠ e₀.hi)
    (hsub3 : ∀ f, vf₃ f = true → 2 * z₃.regs nsDelta < nsDegOf n base z₃ f →
      vf₂ f = true ∧ f ≠ e₀.lo)
    (hdonez : ∀ (i : ℕ) (_hi : i < k) (hm : i < x.regs nsMCur),
      let eid : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hm⟩
      ∀ e, handles eid = some e →
        (vfk e.lo = true → nsDegOf n base z e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vfk e.hi = true → nsDegOf n base z e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))) :
    ∀ (i : ℕ) (_hi : i < k + 1) (hm : i < x.regs nsMCur),
      let eid : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hm⟩
      ∀ e, handles eid = some e →
        (vf₃ e.lo = true → nsDegOf n base z₃ e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vf₃ e.hi = true → nsDegOf n base z₃ e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) := by
  intro i hi hm eid e he
  by_cases hik : i = k
  · subst hik
    have he_eq : e = e₀ := by
      rw [hopt, Option.some.injEq] at he
      exact he.symm
    subst he_eq
    constructor
    · intro hvf3_lo
      by_contra hgt_lo
      push Not at hgt_lo
      exact (hsub3 e.lo hvf3_lo (by rw [hdl_y]; exact hgt_lo)).right rfl
    · intro hvf3_hi
      by_contra hgt_hi
      push Not at hgt_hi
      have h2 := (hsub3 e.hi hvf3_hi (by rw [hdl_y]; exact hgt_hi)).left
      exact (hsub2 e.hi h2 (by rw [hdl2, ← hdeg32 e.hi]; exact hgt_hi)).right rfl
  · obtain ⟨hlo_d, hhi_d⟩ := hdonez i (by omega) hm e he
    have hkeep (v : Fin n)
        (hd : vfk v = true → nsDegOf n base z v ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) :
        vf₃ v = true → nsDegOf n base z₃ v ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1) := by
      intro hvf3
      by_contra hgt
      push Not at hgt
      have h2 := (hsub3 v hvf3 (by rw [hdl_y]; exact hgt)).left
      have h1 := (hsub2 v h2 (by rw [hdl2, ← hdeg32 v]; exact hgt)).left
      have := hd h1
      have := hdegz v
      have := hdeg_y v
      omega
    exact ⟨hkeep e.lo hlo_d, hkeep e.hi hhi_d⟩

private theorem nsShrinkRebuildBody_lo_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfk vf₂ : Fin n → Bool}
    {mk m₂ : Fin n → Option (Fin n)} {x z z₁ z₂ : Data rNS}
    {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {e₀ : UndirectedEdge n} (hkm : k < x.regs nsMCur)
    (hopt : handles ⟨nsActOf n base x k, hG.act_lt k hkm⟩ = some e₀)
    (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z)
    (hreg1 : ∀ i : Fin rNS, i.val ≤ 26 → z₁.regs i = z.regs i) (hm1 : z₁.mem = z.mem)
    (hA2 : NSActiveInv n mCap w base handles m₂ vf₂ ∅ z₂)
    (hFr2 : NSFrame n mCap base z₁ z₂) (ha2_z2 : z₂.regs nsArg2 = e₀.lo.val)
    (hfd2 : ∀ f, vf₂ f = true → nsDegOf n base z₂ f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2)
    (hsub2 : ∀ f, vf₂ f = true → 2 * z₂.regs nsDelta < nsDegOf n base z₂ f →
      vfk f = true ∧ f ≠ e₀.hi) :
    WP w (ram_exact[ nsT0 ← nsArg2; ⟪nsCheckFreeVertCode⟫; nsArg1 ← nsArg1 + nsOneP ]) z₂
      fun z₃ t₂ => ∃ m₃ vf₃,
        NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
        t₂ + 360 * nsViolSum (nsDegOf n base z₃) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₃ ≤
          360 * nsViolSum (nsDegOf n base z₂) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₂ + 20 := by
  let m := x.regs nsMCur
  let delNew := Nat.sqrt (2 * m) + 1
  have hmc_le := nsGraphInv_mCur_le hG
  have hlo_lt := e₀.lo.isLt
  have hme2 : z₂.regs nsMEpoch = m :=
    hFr2.mEpoch_eq.trans ((hreg1 nsMEpoch (by decide)).trans hI.mEpoch)
  have hdl2 : z₂.regs nsDelta = delNew :=
    hFr2.delta_eq.trans ((hreg1 nsDelta (by decide)).trans hI.delta)
  refine WP.bounded hA2.left ?_
  wram_exec [ha2_z2]
  · refine WP.name fun z₂' hz₂' => ?_
    have hbz2' : z₂'.Bounded w := by
      subst hz₂'
      refine ⟨fun i => ?_, hA2.left.right⟩
      by_cases h : i = nsT0
      · subst h
        simp only [Data.set_regs_self]
        rw [← ha2_z2]
        exact hA2.left.left nsArg2
      · simp only [Data.set_regs_of_ne h]
        exact hA2.left.left i
    have hreg2' (i : Fin rNS) (hi : i.val ≤ 27) : z₂'.regs i = z₂.regs i := by
      subst hz₂'
      simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
    have hm2' : z₂'.mem = z₂.mem := by
      rw [hz₂']
      wram_simp
    obtain ⟨z₃, m₃, vf₃, t_c2, hc2_ex, hA3, hFr3, hfd3, hsub3, hpot3⟩ :=
      nsShrinkCheckEndpt_step hSpace hVal e₀.lo hmc_le hA2 hme2 hdl2 hfd2
        hbz2' (fun i hi => hreg2' i (by omega)) hm2' (hz₂'.symm ▸ by wram_simp)
    refine WP.of_execWithin hc2_ex ?_
    have hbr3 := hA3.right.left
    have hFr23 := hFr2.trans ((NSFrame.of_mem_eq hreg2' hm2').trans hFr3)
    have ha1_3 : z₃.regs nsArg1 = k :=
      (hFr23.args_eq nsArg1 (Or.inr (Or.inl rfl))).trans ((hreg1 nsArg1 (by decide)).trans hI.arg1)
    wram_exec [hbr3.regs_oneP, ha1_3]
    · intro hby
      have hreg_y (i : Fin rNS) (hi : i.val ≤ 22) :
          (z₃.set nsArg1 (k + 1)).regs i = z₃.regs i :=
        Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1) _
      have hmc_y : z₃.regs nsMCur = m :=
        hFr23.mCur_eq.trans ((hreg1 nsMCur (by decide)).trans hI.mCur)
      have hme_y : z₃.regs nsMEpoch = m :=
        hFr23.mEpoch_eq.trans ((hreg1 nsMEpoch (by decide)).trans hI.mEpoch)
      have hdl_y : z₃.regs nsDelta = delNew :=
        hFr23.delta_eq.trans ((hreg1 nsDelta (by decide)).trans hI.delta)
      have hdeg_y : ∀ v, nsDegOf n base z₃ v = nsDegOf n base x v :=
        fun v => (hFr23.deg_eq v).trans ((congrFun hm1 _).trans (hI.deg_eq v))
      exact ⟨m₃, vf₃, ⟨hkm, by wram_simp, (hreg_y nsMCur (by decide)).trans hmc_y,
          (hreg_y nsMEpoch (by decide)).trans hme_y, (hreg_y nsDelta (by decide)).trans hdl_y,
          hdeg_y,
          fun i hi => (hFr23.act_eq _ (by omega) (by omega)).trans
            ((congrFun hm1 _).trans (hI.act_eq i hi)),
          fun h => (hFr23.act_eq _ (by omega) (by have := h.isLt; omega)).trans
            ((congrFun hm1 _).trans (hI.heTo_eq h)),
          esModifies_trans hI.mod (hm1 ▸ hFr23.mod),
          nsActiveInv_of_mem_eq hA3 hby hreg_y rfl, hfd3,
          nsShrinkRebuild_done_step (hG := hG) hkm hopt hdl2 hdl_y hI.deg_eq
            (fun v => (hFr3.deg_eq v).trans (congrFun hm2' _)) hdeg_y hsub2 hsub3 hI.done⟩,
        by
          change _ + 360 * nsViolSum (nsDegOf n base z₃) _ vf₃ ≤ _
          omega⟩

private theorem nsShrinkRebuildBody_step {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {x z : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    {k : ℕ} {mk : Fin n → Option (Fin n)} {vfk : Fin n → Bool}
    (hkm : k < x.regs nsMCur) (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z) :
    ∃ z₃ m₃ vf₃ t₁, ExecWithin w nsShrinkRebuildBody z z₃ t₁ ∧
      NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
      t₁ + 360 * nsViolSum (nsDegOf n base z₃) (Nat.sqrt (2 * x.regs nsMCur) + 1) vf₃ ≤
        360 * nsViolSum (nsDegOf n base z) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfk + 48 := by
  let m := x.regs nsMCur
  let delNew := Nat.sqrt (2 * m) + 1
  have hmc_le := nsGraphInv_mCur_le hG
  let eid : Fin mCap := ⟨nsActOf n base x k, hG.act_lt k hkm⟩
  have heid_some : (handles eid).isSome := (hG.act_mem k hkm).left
  cases hopt : handles eid with
  | none => simp [hopt] at heid_some
  | some e₀ =>
    obtain ⟨hto0, hto1⟩ := hG.heTo_eq eid e₀ hopt
    have heid_lt := eid.isLt
    have hlo_lt := e₀.lo.isLt
    have hhi_lt := e₀.hi.isLt
    have hbz := hI.active.left
    have hbrz := hI.active.right.left
    have hact_k : z.mem (base + 5 * n + k) = eid.val := hI.act_eq k hkm
    have hto0_z : z.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val)) = e₀.hi.val := by
      have := hI.heTo_eq ⟨2 * eid.val, by omega⟩
      rw [hto0] at this
      simpa [nsHeToOf, show eid.val + eid.val = 2 * eid.val by omega] using this
    have hto1_z : z.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val + 1)) = e₀.lo.val := by
      have := hI.heTo_eq ⟨2 * eid.val + 1, by omega⟩
      rw [hto1] at this
      simpa [nsHeToOf, show eid.val + eid.val + 1 = 2 * eid.val + 1 by omega] using this
    suffices hwp : WP w nsShrinkRebuildBody z fun z₃ t₁ =>
        ∃ m₃ vf₃, NSShrinkLoopInv n mCap w base handles hG (k + 1) m₃ vf₃ z₃ ∧
          t₁ + 360 * nsViolSum (nsDegOf n base z₃) delNew vf₃ ≤
            360 * nsViolSum (nsDegOf n base z) delNew vfk + 48 by
      obtain ⟨z₃, t₁, he₁, m₃, vf₃, hI₃, hp₁⟩ := hwp
      exact ⟨z₃, m₃, vf₃, t₁, he₁, hI₃, hp₁⟩
    refine WP.bounded hbz ?_
    wram_exec [nsShrinkRebuildBody, hbrz.regs_actBase, hbrz.regs_heToBase, hbrz.regs_oneP,
      hI.arg1, hact_k, hto0_z, hto1_z]
    · refine WP.name fun z₁ hz₁ => ?_
      have hbz1 : z₁.Bounded w := by
        subst hz₁
        wram_bounded
        all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
      have hreg1 (i : Fin rNS) (hi : i.val ≤ 26) : z₁.regs i = z.regs i := by
        subst hz₁
        simp (disch := first | decide | omega) only
          [Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg2), nsSet_regs_of_gt]
      have hm1 : z₁.mem = z.mem := by
        rw [hz₁]
        wram_simp
      obtain ⟨z₂, m₂, vf₂, t_c1, hc1_ex, hA2, hFr2, hfd2, hsub2, hpot2⟩ :=
        nsShrinkCheckEndpt_step hSpace hVal e₀.hi hmc_le hI.active hI.mEpoch hI.delta hI.freeDeg
          hbz1 (fun i hi => hreg1 i (by omega)) hm1 (hz₁.symm ▸ by wram_simp)
      have ha2_z2 : z₂.regs nsArg2 = e₀.lo.val :=
        (hFr2.args_eq nsArg2 (Or.inr (Or.inr rfl))).trans (hz₁.symm ▸ by wram_simp)
      have hvs1 : nsViolSum (nsDegOf n base z₁) delNew vfk =
          nsViolSum (nsDegOf n base z) delNew vfk := by
        rw [show nsDegOf n base z₁ = nsDegOf n base z from funext fun _ => congrFun hm1 _]
      refine WP.of_execWithin hc1_ex
        ((nsShrinkRebuildBody_lo_step hSpace hVal hkm hopt hI hreg1 hm1 hA2 hFr2 ha2_z2 hfd2
          hsub2).mono fun z₃ t₂ ⟨m₃, vf₃, hI₃, hp₂⟩ _ => ⟨m₃, vf₃, hI₃, by
            dsimp only [delNew, m] at hpot2 hp₂ hvs1 ⊢
            omega⟩)

private theorem nsShrinkRebuild_loop_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree : Fin n → Bool}
    {x : Data rNS} {hG : NSGraphInv n mCap base handles vfree x}
    (k : ℕ) (mk : Fin n → Option (Fin n)) (vfk : Fin n → Bool) (z : Data rNS)
    (hI : NSShrinkLoopInv n mCap w base handles hG k mk vfk z) :
    ∃ y mate' vfree' t, ExecWithin w (.loop (.lt nsArg1 nsMCur) nsShrinkRebuildBody) z y t ∧
      NSShrinkLoopInv n mCap w base handles hG (x.regs nsMCur) mate' vfree' y ∧
      t + 360 * nsViolSum (nsDegOf n base y) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfree' ≤
        360 * nsViolSum (nsDegOf n base z) (Nat.sqrt (2 * x.regs nsMCur) + 1) vfk +
          50 * (x.regs nsMCur - k) + 4 := by
  induction hr : x.regs nsMCur - k generalizing k mk vfk z with
  | zero =>
    have hkm : k = x.regs nsMCur := by have := hI.le_m; omega
    subst hkm
    exact ⟨z, mk, vfk, 2, .loop_exit (by simp only [Cond.holds_lt, hI.arg1, hI.mCur]; omega),
      hI, by omega⟩
  | succ d ih =>
    have hkm : k < x.regs nsMCur := by omega
    obtain ⟨z₃, m₃, vf₃, t₁, hs_ex, hI₃, hp₁⟩ := nsShrinkRebuildBody_step hSpace hVal hkm hI
    obtain ⟨y, mate', vfree', t₂, hr_ex, hIy, hp₂⟩ := ih (k + 1) m₃ vf₃ z₃ hI₃ (by omega)
    have hcond : (Cond.lt nsArg1 nsMCur).Holds z := by
      simp [Cond.holds_lt, hI.arg1, hI.mCur, hkm]
    exact ⟨y, mate', vfree', t₁ + t₂ + 2, .loop_iter hcond hs_ex hr_ex, hIy, by omega⟩

private theorem nsShrinkRebuild_final_deg_ok {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vfree vfree' : Fin n → Bool}
    {x y : Data rNS} (hG : NSGraphInv n mCap base handles vfree x)
    (hdl_y : y.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1)
    (hdeg_y : ∀ v : Fin n, nsDegOf n base y v = nsDegOf n base x v)
    (hdone_y : ∀ (i : ℕ), i < x.regs nsMCur → ∀ (hm : i < x.regs nsMCur),
      let eid : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hm⟩
      ∀ e, handles eid = some e →
        (vfree' e.lo = true → nsDegOf n base y e.lo ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1)) ∧
        (vfree' e.hi = true → nsDegOf n base y e.hi ≤ 2 * (Nat.sqrt (2 * x.regs nsMCur) + 1))) :
    ∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta := by
  intro f hf
  rw [hdl_y]
  by_contra hgt
  push Not at hgt
  obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
  have hpos : 0 < (adjL f).length := by
    rw [← hDeg f, ← hdeg_y f]
    omega
  cases hL : adjL f with
  | nil =>
    rw [hL] at hpos
    simp at hpos
  | cons h₀ _ =>
    have hown : nsAdjOwner handles h₀ = some f := (hAdjDll.mem_iff f h₀).mp (by rw [hL]; simp)
    obtain ⟨e₀, _, hopt0, _, _, _, _, _⟩ := nsHeTo_of_adjOwner hG hown
    let eid₀ : Fin mCap := ⟨h₀.val / 2, by omega⟩
    obtain ⟨hpos_lt, hact_eq⟩ := hG.pos_mem eid₀ (by simp [eid₀, hopt0])
    have heid_eq : (⟨nsActOf n base x (nsPosOf n mCap base x eid₀),
      hG.act_lt _ hpos_lt⟩ : Fin mCap) = eid₀ := Fin.ext hact_eq
    have hopt0' : handles ⟨nsActOf n base x (nsPosOf n mCap base x eid₀),
      hG.act_lt _ hpos_lt⟩ = some e₀ := by
      rw [heid_eq]
      exact hopt0
    obtain ⟨hlo_ok, hhi_ok⟩ := hdone_y (nsPosOf n mCap base x eid₀) hpos_lt hpos_lt e₀ hopt0'
    simp only [nsAdjOwner, hopt0] at hown
    by_cases hp : h₀.val % 2 = 0 <;> simp only [hp, ↓reduceIte, Option.some.injEq] at hown
    · subst hown
      have := hlo_ok hf
      omega
    · subst hown
      have := hhi_ok hf
      omega

private theorem nsSqrt_two_le_succ (m : ℕ) : Nat.sqrt (2 * m) ≤ m + 1 := by
  by_contra h
  have h1 : m + 2 ≤ Nat.sqrt (2 * m) := by omega
  have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * m))
  nlinarith

private theorem nsDelta_le_sqrt_bound {mEpoch mCard : ℕ} (hle : mEpoch ≤ 2 * mCard + 2) :
    Nat.sqrt (2 * mEpoch) + 1 ≤ 2 * Nat.sqrt (2 * mCard) + 3 := by
  have hsq : Nat.sqrt (2 * mEpoch) ≤ 2 * Nat.sqrt (2 * mCard) + 2 := by
    by_contra h
    have h1 : 2 * Nat.sqrt (2 * mCard) + 3 ≤ Nat.sqrt (2 * mEpoch) := by omega
    have h2 := (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le (2 * mEpoch))
    have h3 := Nat.lt_succ_sqrt (2 * mCard)
    nlinarith
  omega

private theorem nsShrinkRebuild_initInv {n mCap w base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x z₁ z₂ : Data rNS}
    (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hME_le : x.regs nsMEpoch ≤ 2 * x.regs nsMCur + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ 2 * x.regs nsDelta)
    (hbz2 : z₂.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (hreg2 : ∀ i : Fin rNS, i.val ≤ 22 → z₂.regs i = z₁.regs i)
    (hm2_x : z₂.mem = x.mem) (ha1 : z₂.regs nsArg1 = 0)
    (hmc1' : z₁.regs nsMCur = x.regs nsMCur) (hme1' : z₁.regs nsMEpoch = x.regs nsMCur)
    (hmt1' : z₁.regs nsMatchCnt = x.regs nsMatchCnt)
    (hdl1' : z₁.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1) :
    NSShrinkLoopInv n mCap w base handles hA.right.right.right.right.left 0 mate vfree z₂ := by
  have ⟨_, _, hdel, _, hG, hM, hvf, hpm, hlen1, hlen3⟩ := hA
  have hmc2 : z₂.regs nsMCur = x.regs nsMCur := (hreg2 nsMCur (by decide)).trans hmc1'
  have hme2 : z₂.regs nsMEpoch = x.regs nsMCur := (hreg2 nsMEpoch (by decide)).trans hme1'
  have hdl2 : z₂.regs nsDelta = Nat.sqrt (2 * x.regs nsMCur) + 1 :=
    (hreg2 nsDelta (by decide)).trans hdl1'
  have hdeg_init : ∀ f, vfree f = true →
      nsDegOf n base x f ≤ 4 * (Nat.sqrt (2 * x.regs nsMCur) + 1) + 2 := fun f hf => by
    have h1 : nsDegOf n base x f ≤ 2 * (Nat.sqrt (2 * x.regs nsMEpoch) + 1) := hdel ▸ hFreeDeg f hf
    have h2 := nsDelta_le_sqrt_bound hME_le
    omega
  have hA2 : NSActiveInv n mCap w base handles mate vfree ∅ z₂ :=
    ⟨hbz2, nsBaseRegs_of_eq hbr1 (fun i hi => hreg2 i (by omega)),
      by rw [hdl2, hme2], by rw [hmc2, hme2]; omega,
      nsGraphInv_of_mem hmc2 (fun _ _ _ => congrFun hm2_x _) hG,
      nsMateInv_of_mem ((hreg2 nsMatchCnt (by decide)).trans hmt1')
        (fun _ _ _ => congrFun hm2_x _) hM,
      hvf, hpm, hlen1, hlen3⟩
  exact ⟨Nat.zero_le _, ha1, hmc2, hme2, hdl2, fun _ => congrFun hm2_x _,
    fun _ _ => congrFun hm2_x _, fun _ => congrFun hm2_x _, hm2_x.symm ▸ Modifies.refl _ _, hA2,
    fun f hf => (congrFun hm2_x _).trans_le (hdeg_init f hf), fun _ h _ => by omega⟩

private theorem nsShrinkRebuildCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {mate : Fin n → Option (Fin n)}
    {vfree : Fin n → Bool} {x : Data rNS} (hA : NSActiveInv n mCap w base handles mate vfree ∅ x)
    (hME_le : x.regs nsMEpoch ≤ 2 * x.regs nsMCur + 2)
    (hFreeDeg : ∀ f, vfree f = true → nsDegOf n base x f ≤ 2 * x.regs nsDelta) :
    ∃ y mate' vfree' t, ExecWithin w nsShrinkRebuildCode x y t ∧
    NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧
    y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧
    y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
    (∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + neimanSolomonPotential y ≤ neimanSolomonPotential x + 20 := by
  have ⟨hb, hbr, _, hle1, hG, _, _, _, _, _⟩ := hA
  have hmc_le := nsGraphInv_mCur_le hG
  suffices hwp : WP w nsShrinkRebuildCode x fun y t =>
      ∃ mate' vfree', NSActiveInv n mCap w base handles mate' vfree' ∅ y ∧
        y.regs nsMCur = x.regs nsMCur ∧ y.regs nsMCur ≤ 2 * y.regs nsMEpoch ∧
        y.regs nsMEpoch ≤ 2 * y.regs nsMCur ∧
        (∀ f, vfree' f = true → nsDegOf n base y f ≤ 2 * y.regs nsDelta) ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
        t + neimanSolomonPotential y ≤ neimanSolomonPotential x + 20 by
    obtain ⟨y, t, he, mate', vfree', rest⟩ := hwp
    exact ⟨y, mate', vfree', t, he, rest⟩
  refine WP.bounded hb ?_
  by_cases hsh : x.regs nsMCur + x.regs nsMCur < x.regs nsMEpoch
  · let m := x.regs nsMCur
    let delNew := Nat.sqrt (2 * m) + 1
    wram_exec [nsShrinkRebuildCode, hsh]
    · refine WP.name fun z₀ hz₀ => ?_
      have hbz0 : z₀.Bounded w := by
        subst hz₀
        wram_bounded
        exact hVal.of_le (by omega)
      have hbr0 : NSBaseRegs n mCap base z₀ := nsBaseRegs_of_eq hbr (fun i hi => by
        subst hz₀
        exact Data.set_regs_of_ne (nsReg_ne hi (by decide)) _)
      have hmc0 : z₀.regs nsMCur = x.regs nsMCur := by
        rw [hz₀]
        wram_simp
      have hmt0 : z₀.regs nsMatchCnt = x.regs nsMatchCnt := hz₀.symm ▸ by wram_simp
      have hm0 : z₀.mem = x.mem := by
        rw [hz₀]
        wram_simp
      obtain ⟨z₁, h1_ex, _, hm1, hbr1, hmc1, hmt1, hme1, hdl1, _⟩ :=
        nsRecomputeDeltaCode_exec hVal hbz0 hbr0 (hmc0.symm ▸ hmc_le)
      have hmc1' : z₁.regs nsMCur = m := hmc1.trans hmc0
      have hme1' : z₁.regs nsMEpoch = m := hme1.trans hmc0
      have hm1_x : z₁.mem = x.mem := hm1.trans hm0
      have hdl1' : z₁.regs nsDelta = delNew := hdl1.trans (by rw [hmc0])
      refine WP.of_execWithin h1_ex ?_
      wram_exec [hbr1.regs_zeroP]
      · refine WP.name fun z₂ hz₂ => ?_
        have hbz2 : z₂.Bounded w := by
          subst hz₂
          wram_bounded
          exact hVal.of_le (by omega)
        have hreg2 (i : Fin rNS) (hi : i.val ≤ 22) : z₂.regs i = z₁.regs i := by
          subst hz₂
          exact Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1) _
        have hm2_x : z₂.mem = x.mem := (by
          rw [hz₂]
          wram_simp : z₂.mem = z₁.mem).trans hm1_x
        have hI0 := nsShrinkRebuild_initInv hA hME_le hFreeDeg hbz2 hbr1 hreg2 hm2_x
          (hz₂.symm ▸ by wram_simp) hmc1' hme1' (hmt1.trans hmt0) hdl1'
        obtain ⟨y, mate', vfree', t_l, hl_ex, hIy, hpot_l⟩ :=
          nsShrinkRebuild_loop_exec hSpace hVal 0 mate vfree z₂ hI0
        refine WP.of_execWithin hl_ex fun _ => ?_
        have hviol0 : nsViolSum (nsDegOf n base z₂) delNew vfree ≤ 2 * m :=
          (nsViolSum_le_sum_deg ..).trans
            ((Finset.sum_congr rfl fun v _ => congrFun hm2_x _).trans (nsGraphInv_sum_deg hG)).le
        have hpot_x : nsPotConst * (m + 1) ≤ neimanSolomonPotential x := by
          simp only [neimanSolomonPotential, show ¬ x.regs nsMEpoch ≤ x.regs nsMCur by omega,
            ↓reduceIte]
          exact Nat.mul_le_mul_left nsPotConst (by dsimp only [m]; omega)
        have hpot_y : neimanSolomonPotential y = 0 := by
          simp [neimanSolomonPotential, hIy.mCur, hIy.mEpoch]
        have hsq_le : Nat.sqrt (2 * z₀.regs nsMCur) ≤ m + 1 := hmc0.symm ▸ nsSqrt_two_le_succ m
        have hmc_y := hIy.mCur
        have hme_y := hIy.mEpoch
        refine ⟨mate', vfree', hIy.active, hmc_y, by omega, by omega,
          nsShrinkRebuild_final_deg_ok hG hIy.delta hIy.deg_eq hIy.done, hIy.mod, ?_⟩
        rw [hpot_y]
        unfold nsPotConst at hpot_x
        dsimp only [delNew, m] at hviol0 hpot_x hsq_le
        omega
  · wram_exec [nsShrinkRebuildCode, hbr.regs_zeroP, hsh]
    · intro hby
      have hreg (i : Fin rNS) (hi : i.val ≤ 27) :
          ((x.set nsT0 (x.regs nsMCur + x.regs nsMCur)).set nsT6 0).regs i = x.regs i := by
        simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
      have hmc_y := hreg nsMCur (by decide)
      have hme_y := hreg nsMEpoch (by decide)
      have hdl_y := hreg nsDelta (by decide)
      refine ⟨mate, vfree, nsActiveInv_of_mem_eq hA hby (fun i hi => hreg i (by omega)) rfl,
        hmc_y, by omega, by omega, fun f hf => hdl_y.symm ▸ hFreeDeg f hf, Modifies.refl _ _, by
          rw [neimanSolomonPotential_supported fun i hi => hreg i
            (by simp [nsInputReg] at hi; omega)]
          omega⟩
private theorem nsEdgeSet_card_eq_mCur {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {vfree : Fin n → Bool} {x : Data rNS}
    (hG : NSGraphInv n mCap base s.handles vfree x) : x.regs nsMCur = s.edgeSet.card := by
  rw [hG.mCur_eq]; refine Finset.card_bij (fun eid h => (s.handles eid).get (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h))
    (fun eid h => (s.mem_edgeSet_iff _).mpr ⟨eid, by simp⟩)
    (fun e₁ h₁ e₂ h₂ heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      cases ho1 : s.handles e₁ with
      | none => simp [ho1] at h₁
      | some a =>
        cases ho2 : s.handles e₂ with
        | none => simp [ho2] at h₂
        | some b =>
          simp only [ho1, ho2, Option.get_some] at heq; subst heq
          exact s.handles_inj e₁ e₂ a ho1 ho2)
    (fun e he => by
      obtain ⟨eid, heid⟩ := (s.mem_edgeSet_iff e).mp he
      exact ⟨eid, by simp [heid], by simp [heid]⟩)
private theorem nsInsert_no_len1_ext {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} {a b : Fin n} (hab : a ≠ b)
    (ha : (s.mate a).isNone = true) (hb : (s.mate b).isNone = true)
    (hal : a ≠ e.lo) (hah : a ≠ e.hi) :
    ¬∃ i, Function.update s.handles eid (some e) i = some (UndirectedEdge.mkUnordered a b hab) := by
  rintro ⟨i, hi⟩
  by_cases hie : i = eid
  · subst hie
    simp only [Function.update_self, Option.some.injEq] at hi
    have hmem : a = e.lo ∨ a = e.hi := by
      simp only [UndirectedEdge.mkUnordered] at hi
      split_ifs at hi <;> cases hi <;> simp
    rcases hmem with rfl | rfl
    · exact hal rfl
    · exact hah rfl
  · simp only [Function.update_of_ne hie] at hi
    have hne_s := s.no_len1_aug _ ((s.mem_edgeSet_iff _).mpr ⟨i, hi⟩)
    simp only [Option.isNone_iff_eq_none] at ha hb
    simp only [UndirectedEdge.mkUnordered] at hne_s
    split_ifs at hne_s <;> simp [ha, hb] at hne_s

private theorem nsInsert_old_mem {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (f w : Fin n) (hfl : f ≠ e.lo) (hfh : f ≠ e.hi)
    (h : min f w < max f w)
    (hi : ∃ i, Function.update s.handles eid (some e) i = some ⟨min f w, max f w, h⟩) :
    ⟨min f w, max f w, h⟩ ∈ s.edgeSet := by
  obtain ⟨i, hi⟩ := hi
  by_cases hie : i = eid
  · subst hie
    simp only [Function.update_self, Option.some.injEq] at hi
    have hne1 : f ≠ w := fun he => by
      subst he
      simp at h
    rw [← UndirectedEdge.mkUnordered_eq_minmax hne1 h] at hi
    have hmem : f = e.lo ∨ f = e.hi := by
      simp only [UndirectedEdge.mkUnordered] at hi
      split_ifs at hi <;> cases hi <;> simp
    rcases hmem with rfl | rfl
    · exact absurd rfl hfl
    · exact absurd rfl hfh
  · simp only [Function.update_of_ne hie] at hi
    exact (s.mem_edgeSet_iff _).mpr ⟨i, hi⟩

private theorem nsInsertPost_oneFree_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ z₇ : Data rNS} {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀)
    (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1)
    (hu_vf : (s.mate u₀).isNone = true) (hv_vf : (s.mate v₀).isNone = false)
    (he_eq : UndirectedEdge.mkUnordered u₀ v₀ huv = e)
    (hb7 : z₇.Bounded w) (hm7 : z₇.mem = z₆.mem)
    (hr7 : ∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) (ht0_7 : z₇.regs nsT0 = u₀.val) :
    WP w (nsMarkNotFreeCode nsT0) z₇ fun z₈ t₁ => WP w nsSettleCode z₈ fun y t₂ =>
      Data.Bounded w y → ∃ s' : DynamicMatchingHandleState n mCap,
        s'.handles = Function.update s.handles eid (some e) ∧
        NSInv n mCap w base s' y ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
        t₂ + t₁ + 15 ≤ 220 * z₆.regs nsDelta + 210 ∧
        neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have hmc_le : z₆.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG6
  have hu_m : s.mate u₀ = none := Option.isNone_iff_eq_none.mp hu_vf
  obtain ⟨z₈, h8_ex, hb8, hr8, hr8t, hm8, hG8⟩ :=
    nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := u₀) hbr6 hG6 hu_vf hb7 hr7 hm7
      ht0_7
  let vf8 := Function.update vf0 u₀ false
  have hvf8_sub : ∀ f, vf8 f = true → vf0 f = true ∧ f ≠ e.lo ∧ f ≠ e.hi := fun f hf => by
    obtain ⟨hf', hfu⟩ := nsUpdate_false_true hf
    have hfv : f ≠ v₀ := fun h => by
      subst h
      dsimp only [vf0] at hf'
      rw [hv_vf] at hf'
      cases hf'
    have hne_end (h : f = e.lo ∨ f = e.hi) : False := by
      rw [← he_eq] at h
      simp only [UndirectedEdge.mkUnordered] at h
      split_ifs at h <;> rcases h with rfl | rfl <;> first | exact hfu rfl | exact hfv rfl
    exact ⟨hf', fun h => hne_end (Or.inl h), fun h => hne_end (Or.inr h)⟩
  have hA8 : NSActiveInv n mCap w base handles' s.mate vf8 (insert u₀ ∅) z₈ :=
    nsActiveInv_mk hb8 hbr6 hdel6 hle1_6 (fun i hi => hr8 i (by omega)) hG8
      (nsMateInv_of_mem (hr8 nsMatchCnt (by decide))
        (fun a _ h2 => hm8 a (Or.inl (by omega))) hM6)
      (fun v => by
        by_cases hv : v = u₀
        · subst hv
          simp [vf8]
        · simp [vf8, vf0, hv, Option.isNone_iff_eq_none])
      (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hu_m)
      (fun a b hab ha hb =>
        let ⟨ha0, hal, hah⟩ := hvf8_sub a ha
        let ⟨hb0, _, _⟩ := hvf8_sub b hb
        nsInsert_no_len1_ext hab ha0 hb0 hal hah)
      (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
        let ⟨hf1, h1l, h1h⟩ := hvf8_sub fu hfu
        let ⟨hf2, h2l, h2h⟩ := hvf8_sub fv hfv
        s.no_len3_aug a b hab fu fv hne hf1 hf2 h1 (nsInsert_old_mem fu a h1l h1h h1 hm1)
          h2 (nsInsert_old_mem fv b h2l h2h h2 hm2))
  have hfd8 : ∀ f, vf8 f = true → nsDegOf n base z₈ f ≤ 2 * z₈.regs nsDelta := fun f hf => by
    obtain ⟨hf0, hne_l, hne_h⟩ := hvf8_sub f hf
    change z₈.mem (base + n + f.val) ≤ _
    rw [hm8 _ (Or.inl (by have := f.isLt; omega)), hr8 nsDelta (by decide)]
    exact hdeg_other f (Option.isNone_iff_eq_none.mp hf0) hne_l hne_h
  obtain ⟨y, mate', vfree', restP', hsub, h9_ex, hAy, hFr9, hvf9, _⟩ :=
    nsSettleCode_exec hSpace hVal (degB := 2 * z₈.regs nsDelta) hA8 (by simp)
      ((hr8t nsT0 (Or.inl rfl)).trans ht0_7) (by rw [hr8 nsMEpoch (by decide)]; omega)
      hfd8 (fun p hp => absurd hp (Finset.notMem_empty p))
  have hrp : restP' = ∅ := Finset.subset_empty.mp hsub
  subst hrp
  have hmc_y : y.regs nsMCur = z₆.regs nsMCur := hFr9.mCur_eq.trans (hr8 nsMCur (by decide))
  have hme_y : y.regs nsMEpoch = z₆.regs nsMEpoch := hFr9.mEpoch_eq.trans (hr8 nsMEpoch (by decide))
  have hdeg_u6 : nsDegOf n base z₆ u₀ ≤ 2 * z₆.regs nsDelta + 1 := by
    have hu_end : u₀ = e.lo ∨ u₀ = e.hi := by
      rw [← he_eq]
      simp only [UndirectedEdge.mkUnordered]
      split_ifs <;> simp
    exact hdeg_end u₀ hu_m hu_end
  obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy (by rw [hmc_y, hme_y]; exact hle2_6)
    (fun f hf => by
      have hvf' : vfree' f = true :=
        (hAy.right.right.right.right.right.right.left f).mpr ⟨hf, by simp⟩
      rcases hvf9 f hvf' with h8 | hle
      · rw [hFr9.deg_eq f, hFr9.delta_eq]
        exact hfd8 f h8
      · exact hle)
  have h8d : z₈.regs nsDelta = z₆.regs nsDelta := hr8 nsDelta (by decide)
  exact WP.of_execWithin h8_ex (WP.of_execWithin h9_ex fun _ =>
    ⟨s', hs'_h, hs'_inv, esModifies_trans (nsMod_free hm8) hFr9.mod,
      by omega, by simp [neimanSolomonPotential, hmc_y, hme_y]⟩)

private theorem nsInsertPost_bothFree_activeInv {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ y : Data rNS} (hby : y.Bounded w) (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hreg_y : ∀ i : Fin rNS, i.val ≤ 21 → y.regs i = z₆.regs i)
    (hvlo : (s.mate e.lo).isNone = true) (hvhi : (s.mate e.hi).isNone = true)
    (hGy : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (Function.update (Function.update (fun u => (s.mate u).isNone) e.lo false) e.hi false) y)
    (hMy : NSMateInv n mCap base (Function.update s.handles eid (some e))
      (Function.update (Function.update s.mate e.lo (some e.hi)) e.hi (some e.lo)) y) :
    NSActiveInv n mCap w base (Function.update s.handles eid (some e))
      (Function.update (Function.update s.mate e.lo (some e.hi)) e.hi (some e.lo))
      (Function.update (Function.update (fun u => (s.mate u).isNone) e.lo false) e.hi false)
      ∅ y := by
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  let m' := Function.update (Function.update s.mate e.lo (some e.hi)) e.hi (some e.lo)
  let vf' := Function.update (Function.update vf0 e.lo false) e.hi false
  have hvf_sub : ∀ f, vf' f = true → vf0 f = true ∧ f ≠ e.lo ∧ f ≠ e.hi := fun f hf =>
    let ⟨h1, hne_hi⟩ := nsUpdate_false_true hf
    let ⟨h2, hne_lo⟩ := nsUpdate_false_true h1
    ⟨h2, hne_lo, hne_hi⟩
  exact nsActiveInv_mk hby hbr6 hdel6 hle1_6 hreg_y hGy hMy
    (fun v => by
      by_cases h1 : v = e.hi
      · subst h1
        simp
      · by_cases h2 : v = e.lo
        · subst h2
          simp [h1]
        · simp [h1, h2, Option.isNone_iff_eq_none])
    (fun _ h => nomatch h)
    (fun a b hab ha hb =>
      let ⟨ha0, hal, hah⟩ := hvf_sub a ha
      let ⟨hb0, _, _⟩ := hvf_sub b hb
      nsInsert_no_len1_ext hab ha0 hb0 hal hah)
    (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 => by
      obtain ⟨hf1, hf1l, hf1h⟩ := hvf_sub fu hfu
      obtain ⟨hf2, hf2l, hf2h⟩ := hvf_sub fv hfv
      by_cases ha1 : a = e.hi
      · subst ha1
        have hne1 : fu ≠ e.hi := fun h => by
          subst h
          simp at h1
        exact nsInsert_no_len1_ext hne1 hf1 hvhi hf1l hf1h
          ((UndirectedEdge.mkUnordered_eq_minmax hne1 h1).symm ▸ hm1)
      · by_cases ha2 : a = e.lo
        · subst ha2
          have hne1 : fu ≠ e.lo := fun h => by
            subst h
            simp at h1
          exact nsInsert_no_len1_ext hne1 hf1 hvlo hf1l hf1h
            ((UndirectedEdge.mkUnordered_eq_minmax hne1 h1).symm ▸ hm1)
        · simp only [Function.update_of_ne ha1, Function.update_of_ne ha2] at hab
          exact s.no_len3_aug a b hab fu fv hne hf1 hf2 h1
            (nsInsert_old_mem fu a hf1l hf1h h1 hm1) h2
            (nsInsert_old_mem fv b hf2l hf2h h2 hm2))

private theorem nsInsertPost_bothFree_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₆ z₇ : Data rNS} (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (ha1_6 : z₆.regs nsArg1 = e.lo.val) (ha2_6 : z₆.regs nsArg2 = e.hi.val)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1)
    (hvlo : (s.mate e.lo).isNone = true) (hvhi : (s.mate e.hi).isNone = true)
    (hb7 : z₇.Bounded w) (hm7 : z₇.mem = z₆.mem)
    (hr7 : ∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) (ht0_7 : z₇.regs nsT0 = e.lo.val) :
    WP w (nsMarkNotFreeCode nsT0) z₇ fun z₈ t₁ =>
      WP w (ram_exact[ nsT0 ← nsArg2; ⟪nsMarkNotFreeCode nsT0⟫;
          ⟪nsMatchPairCode nsArg1 nsArg2⟫ ]) z₈ fun y t₂ =>
        Data.Bounded w y → ∃ s' : DynamicMatchingHandleState n mCap,
          s'.handles = Function.update s.handles eid (some e) ∧
          NSInv n mCap w base s' y ∧
          Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
          t₂ + t₁ + 16 ≤ 220 * z₆.regs nsDelta + 210 ∧
          neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have hne_lh : e.lo ≠ e.hi := ne_of_lt e.lt
  have hlo_m : s.mate e.lo = none := Option.isNone_iff_eq_none.mp hvlo
  have hhi_m : s.mate e.hi = none := Option.isNone_iff_eq_none.mp hvhi
  have hhi_lt := e.hi.isLt
  obtain ⟨z₈, h8_ex, hb8, hr8, _, hm8, hG8⟩ :=
    nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := e.lo) hbr6 hG6 hvlo hb7 hr7 hm7
      ht0_7
  refine WP.of_execWithin (by simpa using h8_ex) ?_
  wram_exec [show z₈.regs nsArg2 = e.hi.val from (hr8 nsArg2 (by decide)).trans ha2_6]
  · refine WP.name fun z₈' hz₈' => ?_
    have hbr8 : NSBaseRegs n mCap base z₈ := nsBaseRegs_of_eq hbr6 (fun i hi => hr8 i (by omega))
    have hbz8' : z₈'.Bounded w := by
      subst hz₈'
      wram_bounded
      exact hVal.of_le (by omega)
    have hm8' : z₈'.mem = z₈.mem := by
      rw [hz₈']
      wram_simp
    obtain ⟨z₉, h9_ex, hb9, hr9, _, hm9, hG9⟩ :=
      nsFreeToggle_of_eq false nsT0 (Or.inl rfl) hSpace hVal (u := e.hi) hbr8 hG8
        (by simp [hne_lh.symm, hhi_m]) hbz8'
        (fun i hi => by
          subst hz₈'
          exact Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsT0) _)
        hm8' (hz₈'.symm ▸ by wram_simp)
    have hreg9 (i : Fin rNS) (hi : i.val ≤ 27) : z₉.regs i = z₆.regs i :=
      (hr9 i hi).trans (hr8 i hi)
    have hbr9 : NSBaseRegs n mCap base z₉ := nsBaseRegs_of_eq hbr6 (fun i hi => hreg9 i (by omega))
    have hM9 : NSMateInv n mCap base handles' s.mate z₉ := nsMateInv_of_mem
      (hreg9 nsMatchCnt (by decide))
      (fun a _ h2 => (hm9 a (Or.inl (by omega))).trans (hm8 a (Or.inl (by omega)))) hM6
    have hedge' : ∃ i, handles' i = some (UndirectedEdge.mkUnordered e.lo e.hi hne_lh) :=
      ⟨eid, by
        simp only [handles', Function.update_self]
        congr 1
        rcases e with ⟨lo, hi, hlt⟩
        simp only [UndirectedEdge.mkUnordered, hlt, ↓reduceDIte]⟩
    obtain ⟨y, h10_ex, hby, hry, _, hmy, hMy⟩ :=
      nsMatchPairCode_exec nsArg1 nsArg2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hSpace hVal hb9 hbr9
        ((hreg9 nsArg1 (by decide)).trans ha1_6) ((hreg9 nsArg2 (by decide)).trans ha2_6)
        hne_lh hlo_m hhi_m hedge' hM9
    refine WP.of_execWithin (by simpa using h9_ex) (WP.of_execWithin h10_ex fun _ => ?_)
    have hreg_y (i : Fin rNS) (hi : i.val ≤ 21) : y.regs i = z₆.regs i :=
      (hry i (nsReg_ne hi (by decide)) (nsReg_ne hi (by decide))
        (nsReg_ne hi (by decide))).trans (hreg9 i (by omega))
    have hAy := nsInsertPost_bothFree_activeInv hby hbr6 hdel6 hle1_6 hreg_y hvlo hvhi
      (nsGraphInv_of_mem (hry nsMCur (by decide) (by decide) (by decide))
        (fun a h1 _ => hmy a (Or.inr h1)) hG9) hMy
    obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy
      (by
        rw [hreg_y nsMCur (by decide), hreg_y nsMEpoch (by decide)]
        exact hle2_6)
      (fun f hf => by
        have hvf' := (hAy.right.right.right.right.right.right.left f).mpr ⟨hf, by simp⟩
        obtain ⟨h1, hfh⟩ := nsUpdate_false_true hvf'
        obtain ⟨hf0, hfl⟩ := nsUpdate_false_true h1
        change y.mem (base + n + f.val) ≤ _
        rw [hmy _ (Or.inr (by omega)), hm9 _ (Or.inl (by have := f.isLt; omega)),
          hm8 _ (Or.inl (by have := f.isLt; omega)), hreg_y nsDelta (by decide)]
        exact hdeg_other f (Option.isNone_iff_eq_none.mp hf0) hfl hfh)
    have hd_lo6 := hdeg_end e.lo hlo_m (Or.inl rfl)
    have hd_hi8 : nsDegOf n base z₈ e.hi ≤ 2 * z₆.regs nsDelta + 1 :=
      (hm8 _ (Or.inl (by omega))).trans_le (hdeg_end e.hi hhi_m (Or.inr rfl))
    exact ⟨s', hs'_h, hs'_inv,
      esModifies_trans (nsMod_free hm8)
        (esModifies_trans (nsMod_free hm9) (fun a ha => hmy a (by
          simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
          omega))),
      by omega,
      by simp [neimanSolomonPotential, hreg_y nsMCur (by decide), hreg_y nsMEpoch (by decide)]⟩

private theorem nsInsertPost_z7_props {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) {z₆ z₇ : Data rNS} {e : UndirectedEdge n}
    {v : Fin n} {v2 v3 : ℕ} (hb6 : z₆.Bounded w) (hv2 : v2 ≤ 1) (hv3 : v3 ≤ 1)
    (hz₇ : z₇ = ((((z₆.set nsT6 (base + 4 * n + e.lo.val)).set nsT2 v2).set
      nsT6 (base + 4 * n + e.hi.val)).set nsT3 v3).set nsT0 v.val) :
    z₇.Bounded w ∧ z₇.mem = z₆.mem ∧ (∀ i : Fin rNS, i.val ≤ 27 → z₇.regs i = z₆.regs i) ∧
      z₇.regs nsT0 = v.val := by
  have hlo := e.lo.isLt
  have hhi := e.hi.isLt
  have hv := v.isLt
  subst hz₇
  refine ⟨?_, rfl,
    fun i hi => by simp (disch := first | decide | omega) only [nsSet_regs_of_gt], by wram_simp⟩
  wram_bounded
  all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)

private theorem nsInsertPostCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₆ : Data rNS}
    (hb6 : z₆.Bounded w) (hbr6 : NSBaseRegs n mCap base z₆)
    (hdel6 : z₆.regs nsDelta = Nat.sqrt (2 * z₆.regs nsMEpoch) + 1)
    (hle1_6 : z₆.regs nsMCur ≤ 2 * z₆.regs nsMEpoch)
    (hle2_6 : z₆.regs nsMEpoch ≤ 2 * z₆.regs nsMCur)
    (hG6 : NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆)
    (hM6 : NSMateInv n mCap base (Function.update s.handles eid (some e)) s.mate z₆)
    (ha1_6 : z₆.regs nsArg1 = e.lo.val) (ha2_6 : z₆.regs nsArg2 = e.hi.val)
    (hdeg_other : ∀ f, s.mate f = none → f ≠ e.lo → f ≠ e.hi →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta)
    (hdeg_end : ∀ f, s.mate f = none → (f = e.lo ∨ f = e.hi) →
      nsDegOf n base z₆ f ≤ 2 * z₆.regs nsDelta + 1) :
    ∃ y s' t, ExecWithin w nsInsertPostCode z₆ y t ∧
    s'.handles = Function.update s.handles eid (some e) ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
    t ≤ 220 * z₆.regs nsDelta + 210 ∧ neimanSolomonPotential y ≤ neimanSolomonPotential z₆ := by
  let handles' := Function.update s.handles eid (some e)
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have ⟨hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have hvf_lo6 : z₆.mem (base + 4 * n + e.lo.val) = if vf0 e.lo then 0 else 1 := hG6.vfree_eq e.lo
  have hvf_hi6 : z₆.mem (base + 4 * n + e.hi.val) = if vf0 e.hi then 0 else 1 := hG6.vfree_eq e.hi
  suffices hwp : WP w nsInsertPostCode z₆ fun y t =>
      ∃ s' : DynamicMatchingHandleState n mCap, s'.handles = handles' ∧ NSInv n mCap w base s' y ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₆.mem y.mem ∧
        t ≤ 220 * z₆.regs nsDelta + 210 ∧
        neimanSolomonPotential y ≤ neimanSolomonPotential z₆ by
    obtain ⟨y, t, he, s', hs'h, hs'inv, hmod, ht, hpot⟩ := hwp
    exact ⟨y, s', t, he, hs'h, hs'inv, hmod, ht, hpot⟩
  refine WP.bounded hb6 ?_
  cases hvlo : vf0 e.lo <;> cases hvhi : vf0 e.hi
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec [nsInsertPostCode, hbr6.regs_vFreeBase, hbr6.regs_zeroP, ha1_6, ha2_6, hvf_lo6,
      hvf_hi6]
    · intro hby
      let y := ((((z₆.set nsT6 (base + 4 * n + e.lo.val)).set nsT2 1).set nsT6
        (base + 4 * n + e.hi.val)).set nsT3 1).set nsT6 0
      have hreg_y (i : Fin rNS) (hi : i.val ≤ 22) : y.regs i = z₆.regs i := by
        simp (disch := first | decide | omega) only [y, nsSet_regs_of_gt]
      have hne_end (f : Fin n) (hf : vf0 f = true) : f ≠ e.lo ∧ f ≠ e.hi :=
        ⟨fun h => by simp [h, hvlo] at hf, fun h => by simp [h, hvhi] at hf⟩
      have hAy : NSActiveInv n mCap w base handles' s.mate vf0 ∅ y :=
        nsActiveInv_mk hby hbr6 hdel6 hle1_6 (fun i hi => hreg_y i (by omega))
          (nsGraphInv_of_mem (hreg_y nsMCur (by decide)) (fun _ _ _ => rfl) hG6)
          (nsMateInv_of_mem (hreg_y nsMatchCnt (by decide)) (fun _ _ _ => rfl) hM6)
          (fun v => by simp [vf0, Option.isNone_iff_eq_none]) (fun _ h => nomatch h)
          (fun a b hab ha hb =>
            nsInsert_no_len1_ext hab ha hb (hne_end a ha).left (hne_end a ha).right)
          (fun a b hab fu fv hne hfu hfv h1 hm1 h2 hm2 =>
            s.no_len3_aug a b hab fu fv hne hfu hfv h1
              (nsInsert_old_mem fu a (hne_end fu hfu).left (hne_end fu hfu).right h1 hm1)
              h2 (nsInsert_old_mem fv b (hne_end fv hfv).left (hne_end fv hfv).right h2 hm2))
      obtain ⟨s', hs'_h, _, hs'_inv⟩ := nsActiveInv_to_state hAy
        (by
          rw [hreg_y nsMCur (by decide), hreg_y nsMEpoch (by decide)]
          exact hle2_6)
        (fun f hf => by
          have hvf0 : vf0 f = true := by simp [vf0, hf]
          rw [hreg_y nsDelta (by decide)]
          exact hdeg_other f hf (hne_end f hvf0).left (hne_end f hvf0).right)
      refine ⟨s', hs'_h, hs'_inv, Modifies.refl _ _, by omega, ?_⟩
      rw [neimanSolomonPotential_supported fun i hi => hreg_y i
        (by simp [nsInputReg] at hi; omega)]
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec [nsInsertPostCode, hbr6.regs_vFreeBase, hbr6.regs_zeroP, ha1_6, ha2_6, hvf_lo6,
      hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      exact (nsInsertPost_oneFree_exec hSpace hVal hne_lh.symm hbr6 hdel6 hle1_6 hle2_6 hG6 hM6
        hdeg_other hdeg_end hvhi hvlo (by
          rcases e with ⟨lo, hi, hlt⟩
          simp only [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le, ↓reduceDIte])
        hb7 hm7 hr7 ht0_7).mono fun _ _ h1 => h1.mono fun _ _ h2 hby =>
          let ⟨s', hs'h, hs'inv, hmod, ht, hpy⟩ := h2 hby
          ⟨s', hs'h, hs'inv, hmod, by omega, hpy⟩
  · simp only [hvlo, hvhi, Bool.false_eq_true, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec [nsInsertPostCode, hbr6.regs_vFreeBase, hbr6.regs_zeroP, ha1_6, ha2_6, hvf_lo6,
      hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      exact (nsInsertPost_oneFree_exec hSpace hVal hne_lh hbr6 hdel6 hle1_6 hle2_6 hG6 hM6
        hdeg_other hdeg_end hvlo hvhi (by
          rcases e with ⟨lo, hi, hlt⟩
          simp only [UndirectedEdge.mkUnordered, hlt, ↓reduceDIte])
        hb7 hm7 hr7 ht0_7).mono fun _ _ h1 => h1.mono fun _ _ h2 hby =>
          let ⟨s', hs'h, hs'inv, hmod, ht, hpy⟩ := h2 hby
          ⟨s', hs'h, hs'inv, hmod, by omega, hpy⟩
  · simp only [hvlo, hvhi, ↓reduceIte] at hvf_lo6 hvf_hi6
    wram_exec [nsInsertPostCode, hbr6.regs_vFreeBase, hbr6.regs_zeroP, ha1_6, ha2_6, hvf_lo6,
      hvf_hi6]
    · refine WP.name fun z₇ hz₇ => ?_
      obtain ⟨hb7, hm7, hr7, ht0_7⟩ := nsInsertPost_z7_props hSpace hb6 (by omega) (by omega) hz₇
      exact (nsInsertPost_bothFree_exec hSpace hVal hbr6 hdel6 hle1_6 hle2_6 hG6 hM6 ha1_6 ha2_6
        hdeg_other hdeg_end hvlo hvhi hb7 hm7 hr7 ht0_7).mono fun _ _ h1 =>
          h1.mono fun _ _ h2 hby =>
            let ⟨s', hs'h, hs'inv, hmod, ht, hpy⟩ := h2 hby
            ⟨s', hs'h, hs'inv, hmod, by omega, hpy⟩
private theorem nsDegOf_update_pair {n base : ℕ} {x y : Data rNS} {e : UndirectedEdge n}
    {f : ℕ → ℕ}
    (hlo : y.mem (base + n + e.lo.val) = f (x.mem (base + n + e.lo.val)))
    (hhi : y.mem (base + n + e.hi.val) = f (x.mem (base + n + e.hi.val)))
    (hother : ∀ v : Fin n, v ≠ e.lo → v ≠ e.hi →
      y.mem (base + n + v.val) = x.mem (base + n + v.val)) :
    ∀ v : Fin n, nsDegOf n base y v =
      if v = e.lo ∨ v = e.hi then f (nsDegOf n base x v) else nsDegOf n base x v := fun v => by
  by_cases h1 : v = e.hi
  · subst h1; simp only [or_true, ↓reduceIte, nsDegOf]; exact hhi
  · by_cases h2 : v = e.lo
    · subst h2; simp only [true_or, ↓reduceIte, nsDegOf]; exact hlo
    · simp only [h1, h2, or_self, ↓reduceIte, nsDegOf]; exact hother v h2 h1
private theorem nsMem_update_single {α : Type*} [DecidableEq α] {f : α → ℕ} {x y : Data rNS}
    {k i : α} {v : ℕ} (hk : i = k → y.mem (f i) = v) (ho : i ≠ k → y.mem (f i) = x.mem (f i)) :
    y.mem (f i) = if i = k then v else x.mem (f i) := by
  by_cases h : i = k
  · subst h; simp only [↓reduceIte]; exact hk rfl
  · simp only [h, ↓reduceIte]; exact ho h
private theorem nsKeepT01_ne (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) (r : Fin rNS)
    (hr : 37 ≤ r.val) : i ≠ r := fun e => by
  subst e; rcases hi with h | rfl | rfl <;> [omega; exact absurd hr (by decide);
    exact absurd hr (by decide)]
private theorem nsInsertPreCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha0 : x.regs nsArg0 = eid.val) (ha1 : x.regs nsArg1 = e.lo.val)
    (ha2 : x.regs nsArg2 = e.hi.val) (hmc_lt : x.regs nsMCur < mCap)
    (hlo_d : x.mem (base + n + e.lo.val) ≤ 2 * mCap)
    (hhi_d : x.mem (base + n + e.hi.val) ≤ 2 * mCap) :
    ∃ z₁, ExecWithin w nsInsertPreCode x z₁ 21 ∧ z₁.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMCur → z₁.regs i = x.regs i) ∧
    z₁.regs nsMCur = x.regs nsMCur + 1 ∧
    z₁.regs nsT0 = 2 * eid.val ∧ z₁.regs nsT1 = 2 * eid.val + 1 ∧
    z₁.regs nsT3 = e.lo.val ∧ z₁.regs nsT4 = 2 * eid.val ∧ (∀ v : Fin n, nsDegOf n base z₁ v =
    nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0) ∧ (∀ i < mCap, nsActOf n base z₁ i =
    if i = x.regs nsMCur then eid.val else nsActOf n base x i) ∧
    (∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
    if i = eid then x.regs nsMCur else nsPosOf n mCap base x i) ∧
    (∀ h : Fin (2 * mCap), nsHeToOf n mCap base z₁ h = if h.val = 2 * eid.val then e.hi.val
    else if h.val = 2 * eid.val + 1 then e.lo.val else nsHeToOf n mCap base x h) ∧
    (∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
    base + 5 * n + 4 * mCap ≤ a → z₁.mem a = x.mem a) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₁.mem := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have h2e : eid.val + eid.val = 2 * eid.val := by omega
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [nsInsertPreCode, hbr.regs_oneP, hbr.regs_heToBase, hbr.regs_actBase,
    hbr.regs_posBase, hbr.regs_degBase, ha0, ha1, ha2]
  · intro hby
    refine ⟨le_rfl, hby, fun i hi hne => by
        simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
          nsSet_regs_of_gt],
      by wram_simp, by wram_simp [h2e], by wram_simp [h2e], by wram_simp, by wram_simp [h2e],
      fun v => ?_, fun i hi => ?_, fun i => ?_, fun h => ?_,
      fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
        wram_simp⟩
    · refine (nsDegOf_update_pair (e := e) (f := (· + 1)) (x := x)
        (by have := Fin.val_ne_of_ne hne_lh; wram_simp)
        (by have := Fin.val_ne_of_ne hne_lh.symm; wram_simp)
        (fun u h1 h2 => by
          have h1' := Fin.val_ne_of_ne h1
          have h2' := Fin.val_ne_of_ne h2
          wram_simp [h1', h2']) v).trans (by split_ifs <;> omega)
    · exact nsMem_update_single (f := fun j => base + 5 * n + j) (x := x)
        (fun h => by rw [h]; wram_simp) (fun _ => by wram_simp)
    · exact nsMem_update_single (f := fun j : Fin mCap => base + 5 * n + mCap + j.val) (x := x)
        (fun h => by rw [h]; wram_simp) (fun h => by have := Fin.val_ne_of_ne h; wram_simp)
    · by_cases h1 : h.val = 2 * eid.val
      · simp only [h1, ↓reduceIte, nsHeToOf]
        wram_simp [h2e, h1]
      · by_cases h2 : h.val = 2 * eid.val + 1
        · simp only [h2, ↓reduceIte, nsHeToOf]
          wram_simp [h2e, h2]
          simp only [show 2 * eid.val + 1 ≠ 2 * eid.val by omega, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte, nsHeToOf]
          wram_simp [h2e]

private theorem nsFreeEndpt_exec {n mCap w base : ℕ} (isPush isLo : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {vSelf vOther : Fin n} {hNod : Fin (2 * mCap)} {vfSelf : Bool} {x : Data rNS}
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (haSelf : x.regs (if isLo then nsArg1 else nsArg2) = vSelf.val)
    (haOther : x.regs (if isLo then nsArg2 else nsArg1) = vOther.val)
    (htNod : x.regs (if isLo then nsT1 else nsT0) = hNod.val)
    (hvf_mem : x.mem (base + 4 * n + vSelf.val) = if vfSelf then 0 else 1)
    (hDll : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) owner lists)
    (hOwn : vfSelf = true → owner hNod = if isPush then none else some vOther) :
    ∃ y fl', ExecWithin w (if isPush then (if isLo then nsPushFreeLoCode else nsPushFreeHiCode)
      else (if isLo then nsPopFreeLoCode else nsPopFreeHiCode)) x y 22 ∧ y.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
    (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
    DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
      (nsFreeNextOf n mCap base y)
      (if vfSelf then Function.update owner hNod (if isPush then some vOther else none)
        else owner) fl' := by
  have ⟨hvS, hvO, hhN⟩ : _ ∧ _ ∧ _ := ⟨vSelf.isLt, vOther.isLt, hNod.isLt⟩
  cases vfSelf with
  | false =>
    suffices hwp : WP w (if isPush then (if isLo then nsPushFreeLoCode else nsPushFreeHiCode)
        else (if isLo then nsPopFreeLoCode else nsPopFreeHiCode)) x fun y t =>
        t ≤ 22 ∧ y.Bounded w ∧
        (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧ y.mem = x.mem by
      obtain ⟨y, t, he, ht, hby, hry, hmy⟩ := hwp
      refine ⟨y, lists, he.mono ht, hby, hry, fun a _ => congrFun hmy a, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact DLLInv.of_mem_eq (fun _ _ _ => congrFun hmy _) (fun _ _ _ => congrFun hmy _)
        (fun _ _ _ => congrFun hmy _) hDll
    simp only [Bool.false_eq_true, ↓reduceIte] at hvf_mem
    cases isPush <;> cases isLo <;>
    · simp only [Bool.false_eq_true, ↓reduceIte] at haSelf ⊢
      refine WP.bounded hb ?_
      wram_exec [nsPushFreeLoCode, nsPushFreeHiCode, nsPopFreeLoCode, nsPopFreeHiCode,
        hbr.regs_vFreeBase, hbr.regs_zeroP, haSelf, hvf_mem]
      · exact fun hby => ⟨by omega, hby, fun i hi => by
          rcases hi with h | rfl | rfl
          · simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
          · wram_simp
          · wram_simp, rfl⟩
  | true =>
    have hown := hOwn rfl
    suffices hwp : WP w (if isPush then (if isLo then nsPushFreeLoCode else nsPushFreeHiCode)
        else (if isLo then nsPopFreeLoCode else nsPopFreeHiCode)) x fun y t =>
        ∃ fl', t ≤ 22 ∧ y.Bounded w ∧
        (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → y.regs i = x.regs i) ∧
        (∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
          base + 5 * n + 12 * mCap ≤ a → y.mem a = x.mem a) ∧
        DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
          (nsFreeNextOf n mCap base y)
          (Function.update owner hNod (if isPush then some vOther else none)) fl' by
      obtain ⟨y, t, he, fl', ht, rest⟩ := hwp
      simp only [↓reduceIte]
      exact ⟨y, fl', he.mono ht, rest⟩
    simp only [↓reduceIte] at hvf_mem
    cases isPush <;> cases isLo <;>
    · simp only [Bool.false_eq_true, ↓reduceIte] at haSelf haOther htNod hown ⊢
      refine WP.bounded hb ?_
      wram_exec [nsPushFreeLoCode, nsPushFreeHiCode, nsPopFreeLoCode, nsPopFreeHiCode,
        hbr.regs_vFreeBase, hbr.regs_zeroP, haSelf, haOther, htNod, hvf_mem]
      · refine WP.name fun z hz => ?_
        have hbz : z.Bounded w := by
          subst hz
          wram_bounded
          all_goals exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
        have hbrz : NSBaseRegs n mCap base z := nsBaseRegs_of_eq hbr (fun i hi => by
          subst hz
          simp (disch := first | decide | omega) only [nsSet_regs_of_gt])
        have hregz (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) : z.regs i = x.regs i := by
          subst hz
          rcases hi with h | rfl | rfl
          · simp (disch := first | decide | omega) only [nsSet_regs_of_gt]
          · wram_simp
          · wram_simp
        have hmz : z.mem = x.mem := by
          rw [hz]
          wram_simp
        have ht3 : z.regs nsT3 = vOther.val := hz.symm ▸ by wram_simp
        have ht4 : z.regs nsT4 = hNod.val := hz.symm ▸ by wram_simp
        have hdll_z := nsDllInv_if true (DLLInv.of_mem_eq (fun _ _ _ => congrFun hmz _)
          (fun _ _ _ => congrFun hmz _) (fun _ _ _ => congrFun hmz _) hDll)
        first
        | (obtain ⟨y, hy_ex, hby, hry, hmy, hdll⟩ :=
            nsDllPushCode_exec true hSpace hVal (v₀ := vOther) (h₀ := hNod) hbz hbrz
              ht3 ht4 hdll_z hown
           exact WP.of_execWithin hy_ex fun _ =>
            ⟨Function.update lists vOther (hNod :: lists vOther), by omega, hby,
              fun i hi => (hry i (nsKeepT01_ne i hi nsT6 (by decide))
                (nsKeepT01_ne i hi nsT7 (by decide))).trans (hregz i hi),
              fun a ha => (hmy a (by simpa using ha)).trans (congrFun hmz a),
              by
                simp only [↓reduceIte] at hdll
                exact hdll⟩)
        | (obtain ⟨y, hy_ex, hby, hry, hmy, hdll⟩ :=
            nsDllPopCode_exec true hSpace (v₀ := vOther) (h₀ := hNod) hbz hbrz
              ht3 ht4 hdll_z hown
           exact WP.of_execWithin hy_ex fun _ =>
            ⟨Function.update lists vOther ((lists vOther).erase hNod), by omega, hby,
              fun i hi => (hry i (nsKeepT01_ne i hi nsT5 (by decide))
                (nsKeepT01_ne i hi nsT6 (by decide))
                (nsKeepT01_ne i hi nsT7 (by decide))).trans (hregz i hi),
              fun a ha => (hmy a (by simpa using ha)).trans (congrFun hmz a),
              by
                simp only [↓reduceIte] at hdll
                exact hdll⟩)
private theorem nsAdjPair_exec {n mCap w base : ℕ} (isPush : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    {vLo vHi : Fin n} {h0 h1 : Fin (2 * mCap)} {x : Data rNS} (hne_v : vLo ≠ vHi)
    (hne_h : h0 ≠ h1) (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha2 : x.regs nsArg2 = vHi.val) (ht1 : x.regs nsT1 = h1.val)
    (ht3 : x.regs nsT3 = vLo.val) (ht4 : x.regs nsT4 = h0.val)
    (hDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
    (nsAdjNextOf n mCap base x) owner lists) (hOwn0 : owner h0 = if isPush then none else some vLo)
    (hOwn1 : owner h1 = if isPush then none else some vHi) : ∃ z₂ z₂' z₃,
    ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) x z₂
    (if isPush then 14 else 15) ∧
    ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 ∧
    ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₂' z₃
    (if isPush then 14 else 15) ∧ z₃.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → z₃.regs i = x.regs i) ∧
    (∀ a, a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
    base + 5 * n + 8 * mCap ≤ a → z₃.mem a = x.mem a) ∧
    DLLInv n (2 * mCap) (nsAdjHeadOf n base z₃) (nsAdjPrevOf n mCap base z₃)
    (nsAdjNextOf n mCap base z₃)
    (Function.update (Function.update owner h0 (if isPush then some vLo else none))
    h1 (if isPush then some vHi else none)) (Function.update (Function.update lists vLo
    (if isPush then h0 :: lists vLo else (lists vLo).erase h0))
    vHi (if isPush then h1 :: lists vHi else (lists vHi).erase h1)) := by
  have hvHi := vHi.isLt; have hh1 := h1.isLt
  have hdll1 := nsDllInv_if false hDll
  have hstep1 : ∃ z₂, ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false)
      x z₂ (if isPush then 14 else 15) ∧ z₂.Bounded w ∧
      (∀ i : Fin rNS, i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1 → z₂.regs i = x.regs i) ∧
      (∀ a, a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
        base + 5 * n + 8 * mCap ≤ a → z₂.mem a = x.mem a) ∧
      DLLInv n (2 * mCap)
        (fun v => z₂.mem ((if false then base + 3 * n else base + 2 * n) + v.val))
        (fun h => z₂.mem ((if false then base + 5 * n + 8 * mCap else base + 5 * n + 4 * mCap) +
          h.val))
        (fun h => z₂.mem ((if false then base + 5 * n + 10 * mCap else base + 5 * n + 6 * mCap) +
          h.val))
        (Function.update owner h0 (if isPush then some vLo else none))
        (Function.update lists vLo (if isPush then h0 :: lists vLo else (lists vLo).erase h0)) := by
    cases isPush
    · simp only [Bool.false_eq_true, ↓reduceIte] at hOwn0 ⊢
      obtain ⟨z₂, he, hb2, hr2, hm2, hd2⟩ :=
        nsDllPopCode_exec false hSpace (v₀ := vLo) (h₀ := h0) hb hbr ht3 ht4 hdll1 hOwn0
      exact ⟨z₂, he, hb2, fun i hi => hr2 i (nsKeepT01_ne i hi nsT5 (by decide))
        (nsKeepT01_ne i hi nsT6 (by decide)) (nsKeepT01_ne i hi nsT7 (by decide)),
        fun a ha => hm2 a (by simpa using ha), hd2⟩
    · simp only [↓reduceIte] at hOwn0 ⊢
      obtain ⟨z₂, he, hb2, hr2, hm2, hd2⟩ :=
        nsDllPushCode_exec false hSpace hVal (v₀ := vLo) (h₀ := h0) hb hbr ht3 ht4 hdll1 hOwn0
      exact ⟨z₂, he, hb2, fun i hi => hr2 i (nsKeepT01_ne i hi nsT6 (by decide))
        (nsKeepT01_ne i hi nsT7 (by decide)), fun a ha => hm2 a (by simpa using ha), hd2⟩
  obtain ⟨z₂, h2_ex, hb2, hr2, hm2, hdll2⟩ := hstep1
  let z₂' := (z₂.set nsT3 vHi.val).set nsT4 h1.val
  have h2'_ex : ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 :=
    ⟨2, le_rfl, (Exec.op (y := z₂.set nsT3 vHi.val)
        (by simp [Op.eval_copy, hr2 nsArg2 (Or.inl (by decide)), ha2])).seq
      (Exec.op (by simp [Op.eval_copy, z₂', Data.set_regs_of_ne (by decide : nsT1 ≠ nsT3),
        hr2 nsT1 (Or.inr (Or.inr rfl)), ht1]))⟩
  have hbz2' : z₂'.Bounded w := by dsimp only [z₂']; wram_bounded <;> exact hVal.of_le (by omega)
  have hreg2' (i : Fin rNS) (hi : i.val ≤ 27 ∨ i = nsT0 ∨ i = nsT1) : z₂'.regs i = z₂.regs i := by
    rcases hi with h | rfl | rfl
    · simp (disch := first | decide | omega) only [z₂', nsSet_regs_of_gt]
    · simp [z₂']
    · simp [z₂']
  have hbr2' : NSBaseRegs n mCap base z₂' := nsBaseRegs_of_eq hbr fun i hi =>
    (hreg2' i (Or.inl (by omega))).trans (hr2 i (Or.inl (by omega)))
  cases isPush
  · simp only [Bool.false_eq_true, ↓reduceIte] at hOwn1 hdll2 ⊢
    obtain ⟨z₃, h3_ex, hb3, hr3, hm3, hdll3⟩ := nsDllPopCode_exec false hSpace (v₀ := vHi)
      (h₀ := h1) hbz2' hbr2' (by simp [z₂']) (by simp [z₂']) hdll2
      (by simp [Function.update_of_ne hne_h.symm, hOwn1])
    exact ⟨z₂, z₂', z₃, h2_ex, h2'_ex, h3_ex, hb3,
      fun i hi => (hr3 i (nsKeepT01_ne i hi nsT5 (by decide)) (nsKeepT01_ne i hi nsT6 (by decide))
        (nsKeepT01_ne i hi nsT7 (by decide))).trans ((hreg2' i hi).trans (hr2 i hi)),
      fun a ha => (hm3 a (by simpa using ha)).trans (hm2 a ha),
      by simp only [Function.update_of_ne hne_v.symm, Bool.false_eq_true, ↓reduceIte] at hdll3
         exact hdll3⟩
  · simp only [↓reduceIte] at hOwn1 hdll2 ⊢
    obtain ⟨z₃, h3_ex, hb3, hr3, hm3, hdll3⟩ := nsDllPushCode_exec false hSpace hVal (v₀ := vHi)
      (h₀ := h1) hbz2' hbr2' (by simp [z₂']) (by simp [z₂']) hdll2
      (by simp [Function.update_of_ne hne_h.symm, hOwn1])
    exact ⟨z₂, z₂', z₃, h2_ex, h2'_ex, h3_ex, hb3,
      fun i hi => (hr3 i (nsKeepT01_ne i hi nsT6 (by decide))
        (nsKeepT01_ne i hi nsT7 (by decide))).trans ((hreg2' i hi).trans (hr2 i hi)),
      fun a ha => (hm3 a (by simpa using ha)).trans (hm2 a ha),
      by simp only [Function.update_of_ne hne_v.symm, Bool.false_eq_true, ↓reduceIte] at hdll3
         exact hdll3⟩
private theorem nsDll_of_mem {n mCap hdB pvB nxB : ℕ} {x y : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : ∀ a, (hdB ≤ a ∧ a < hdB + n) ∨ (pvB ≤ a ∧ a < pvB + 2 * mCap) ∨
      (nxB ≤ a ∧ a < nxB + 2 * mCap) → y.mem a = x.mem a)
    (hD : DLLInv n (2 * mCap) (fun v => x.mem (hdB + v.val))
      (fun k => x.mem (pvB + k.val)) (fun k => x.mem (nxB + k.val)) owner lists) :
    DLLInv n (2 * mCap) (fun v => y.mem (hdB + v.val))
      (fun k => y.mem (pvB + k.val)) (fun k => y.mem (nxB + k.val)) owner lists := by
  have ha : (fun v : Fin n => y.mem (hdB + v.val)) = fun v => x.mem (hdB + v.val) :=
    funext fun v => h _ (Or.inl ⟨by omega, by have := v.isLt; omega⟩)
  have hb : (fun k : Fin (2 * mCap) => y.mem (pvB + k.val)) = fun k => x.mem (pvB + k.val) :=
    funext fun k => h _ (Or.inr (Or.inl ⟨by omega, by have := k.isLt; omega⟩))
  have hc : (fun k : Fin (2 * mCap) => y.mem (nxB + k.val)) = fun k => x.mem (nxB + k.val) :=
    funext fun k => h _ (Or.inr (Or.inr ⟨by omega, by have := k.isLt; omega⟩))
  rw [ha, hb, hc]
  exact hD

private theorem nsAdjDll_of_mem {n mCap base : ℕ} {x y : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : ∀ a, (base + 2 * n ≤ a ∧ a < base + 3 * n) ∨
      (base + 5 * n + 4 * mCap ≤ a ∧ a < base + 5 * n + 8 * mCap) → y.mem a = x.mem a)
    (hD : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap) (nsAdjHeadOf n base y) (nsAdjPrevOf n mCap base y)
      (nsAdjNextOf n mCap base y) owner lists :=
  nsDll_of_mem (hdB := base + 2 * n) (pvB := base + 5 * n + 4 * mCap)
    (nxB := base + 5 * n + 6 * mCap)
    (fun a ha => h a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)) hD

private theorem nsFreeDll_of_mem {n mCap base : ℕ} {x y : Data rNS}
    {owner : Fin (2 * mCap) → Option (Fin n)} {lists : Fin n → List (Fin (2 * mCap))}
    (h : ∀ a, (base + 3 * n ≤ a ∧ a < base + 4 * n) ∨
      (base + 5 * n + 8 * mCap ≤ a ∧ a < base + 5 * n + 12 * mCap) → y.mem a = x.mem a)
    (hD : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) owner lists) :
    DLLInv n (2 * mCap) (nsFreeHeadOf n base y) (nsFreePrevOf n mCap base y)
      (nsFreeNextOf n mCap base y) owner lists :=
  nsDll_of_mem (hdB := base + 3 * n) (pvB := base + 5 * n + 8 * mCap)
    (nxB := base + 5 * n + 10 * mCap)
    (fun a ha => h a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega)) hD
private theorem fin_half_ne_of_ne_pair {mCap : ℕ} {eid : Fin mCap} {h : Fin (2 * mCap)}
    (hh0 : h ≠ ⟨2 * eid.val, by omega⟩) (hh1 : h ≠ ⟨2 * eid.val + 1, by omega⟩) :
    (⟨h.val / 2, by omega⟩ : Fin mCap) ≠ eid := fun he => by
  have hd : h.val / 2 = eid.val := congrArg Fin.val he; by_cases hp : h.val % 2 = 0
  · exact hh0 (Fin.ext (by dsimp; omega))
  · exact hh1 (Fin.ext (by dsimp; omega))
private theorem nsMem_frame_adj_free2 {n mCap base : ℕ} {z₁ z₃ z₄ z₅ : Data rNS}
    (hm3 : ∀ a, a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a → z₃.mem a = z₁.mem a)
    (hm4 : ∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₄.mem a = z₃.mem a)
    (hm5 : ∀ a, a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₄.mem a) :
    ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a := fun a ha => by
  have ha1' : a < base + 3 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 8 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a := by rcases ha with h | ⟨h1, h2⟩ | h <;> omega
  have ha2' : a < base + 2 * n ∨ (base + 3 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 8 * mCap ≤ a := by rcases ha with h | ⟨h1, h2⟩ | h <;> omega
  exact (hm5 a ha1').trans ((hm4 a ha1').trans (hm3 a ha2'))
private theorem nsAdjOwner_update {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (eid : Fin mCap) (v : Option (UndirectedEdge n)) :
    Function.update (Function.update (nsAdjOwner handles)
      ⟨2 * eid.val, by have := eid.isLt; omega⟩ (v.map (·.lo)))
      ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ (v.map (·.hi)) =
      nsAdjOwner (Function.update handles eid v) := by
  have heid_lt := eid.isLt
  funext h; by_cases hh1 : h = ⟨2 * eid.val + 1, by omega⟩
  · subst hh1; have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid :=
      Fin.ext (by dsimp; omega)
    cases v <;> simp [nsAdjOwner, hd]
  · by_cases hh0 : h = ⟨2 * eid.val, by omega⟩
    · subst hh0; cases v <;> simp [nsAdjOwner, hh1]
    · simp [Function.update_of_ne hh1, Function.update_of_ne hh0, nsAdjOwner,
        fin_half_ne_of_ne_pair hh0 hh1]
private theorem nsFreeOwner_update {n mCap : ℕ} (handles : Fin mCap → Option (UndirectedEdge n))
    (vf : Fin n → Bool) (eid : Fin mCap) (e : UndirectedEdge n) (isIns : Bool)
    (hcur : handles eid = if isIns then none else some e) :
    (if vf e.hi then Function.update
        (if vf e.lo then Function.update (nsFreeOwner handles vf)
          ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ (if isIns then some e.hi else none)
          else nsFreeOwner handles vf)
        ⟨2 * eid.val, by have := eid.isLt; omega⟩ (if isIns then some e.lo else none)
     else if vf e.lo then Function.update (nsFreeOwner handles vf)
        ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ (if isIns then some e.hi else none)
        else nsFreeOwner handles vf) =
      nsFreeOwner (Function.update handles eid (if isIns then some e else none)) vf := by
  have heid_lt := eid.isLt
  have h01 : (⟨2 * eid.val, by omega⟩ : Fin (2 * mCap)) ≠ ⟨2 * eid.val + 1, by omega⟩ :=
    fun he => by have := congrArg Fin.val he; dsimp at this; omega
  funext h; by_cases hh0 : h = ⟨2 * eid.val, by omega⟩
  · subst hh0; cases isIns <;> cases hvhi : vf e.hi <;> cases hvlo : vf e.lo <;>
      simp [h01, nsFreeOwner, hcur, hvhi]
  · by_cases hh1 : h = ⟨2 * eid.val + 1, by omega⟩
    · subst hh1; have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid :=
        Fin.ext (by dsimp; omega)
      cases isIns <;> cases hvlo : vf e.lo <;> cases hvhi : vf e.hi <;>
        simp [hh0, nsFreeOwner, hd, hcur, hvlo]
    · cases isIns <;> cases vf e.hi <;> cases vf e.lo <;>
        simp [Function.update_of_ne hh0, Function.update_of_ne hh1, nsFreeOwner,
          fin_half_ne_of_ne_pair hh0 hh1]
private theorem nsInsert_handles_inj_card {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_none : s.handles eid = none) (he_notmem : e ∉ s.edgeSet) :
    (∀ e₁ e₂ e', Function.update s.handles eid (some e) e₁ = some e' →
      Function.update s.handles eid (some e) e₂ = some e' → e₁ = e₂) ∧
    (Finset.univ.filter fun i : Fin mCap =>
      (Function.update s.handles eid (some e) i).isSome).card = x.regs nsMCur + 1 := by
  let handles' := Function.update s.handles eid (some e)
  constructor
  · intro e₁ e₂ e' h1 h2
    by_cases he1 : e₁ = eid <;> by_cases he2 : e₂ = eid
    · exact he1.trans he2.symm
    · subst he1
      simp only [Function.update_self, Option.some.injEq] at h1
      subst h1
      simp only [Function.update_of_ne he2] at h2
      exact absurd ((s.mem_edgeSet_iff e).mpr ⟨e₂, h2⟩) he_notmem
    · subst he2
      simp only [Function.update_self, Option.some.injEq] at h2
      subst h2
      simp only [Function.update_of_ne he1] at h1
      exact absurd ((s.mem_edgeSet_iff e).mpr ⟨e₁, h1⟩) he_notmem
    · simp only [Function.update_of_ne he1, Function.update_of_ne he2] at h1 h2
      exact s.handles_inj e₁ e₂ e' h1 h2
  · rw [hG.mCur_eq]
    have hfe : (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome) =
        insert eid (Finset.univ.filter fun i : Fin mCap => (s.handles i).isSome) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, handles']
      by_cases hi : i = eid
      · subst hi
        simp
      · simp [hi]
    rw [hfe, Finset.card_insert_of_notMem (by simp [heid_none])]

private theorem nsInsert_graphInv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₁ z₆ : Data rNS}
    {adjL fl₅ : Fin n → List (Fin (2 * mCap))} (eid : Fin mCap) (e : UndirectedEdge n)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_none : s.handles eid = none) (he_notmem : e ∉ s.edgeSet)
    (hmc_lt : x.regs nsMCur < mCap) (hmc6 : z₆.regs nsMCur = x.regs nsMCur + 1)
    (hm1_o : ∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
      base + 5 * n + 4 * mCap ≤ a → z₁.mem a = x.mem a)
    (hm6_to_1 : ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₆.mem a = z₁.mem a)
    (hact1 : ∀ i < mCap, nsActOf n base z₁ i =
      if i = x.regs nsMCur then eid.val else nsActOf n base x i)
    (hpos1 : ∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
      if i = eid then x.regs nsMCur else nsPosOf n mCap base x i)
    (hto1 : ∀ h : Fin (2 * mCap), nsHeToOf n mCap base z₁ h =
      if h.val = 2 * eid.val then e.hi.val
      else if h.val = 2 * eid.val + 1 then e.lo.val else nsHeToOf n mCap base x h)
    (hDeg : ∀ v, nsDegOf n base x v = (adjL v).length)
    (hdeg_z6 : ∀ v, nsDegOf n base z₆ v =
      nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0)
    (hdll_a6 : DLLInv n (2 * mCap) (nsAdjHeadOf n base z₆) (nsAdjPrevOf n mCap base z₆)
      (nsAdjNextOf n mCap base z₆) (nsAdjOwner (Function.update s.handles eid (some e)))
      (Function.update (Function.update adjL e.lo (⟨2 * eid.val, by have := eid.isLt; omega⟩ ::
        adjL e.lo)) e.hi (⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ :: adjL e.hi)))
    (hdll_f6 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₆) (nsFreePrevOf n mCap base z₆)
      (nsFreeNextOf n mCap base z₆)
      (nsFreeOwner (Function.update s.handles eid (some e)) (fun u => (s.mate u).isNone)) fl₅) :
    NSGraphInv n mCap base (Function.update s.handles eid (some e))
      (fun u => (s.mate u).isNone) z₆ := by
  let handles' := Function.update s.handles eid (some e)
  have ⟨heid_lt, hne_lh⟩ : _ ∧ _ := ⟨eid.isLt, ne_of_lt e.lt⟩
  have hact_z6 (i : ℕ) (hi : i < mCap) :
      nsActOf n base z₆ i = if i = x.regs nsMCur then eid.val else nsActOf n base x i :=
    (hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans (hact1 i hi)
  have hpos_z6 (i : Fin mCap) :
      nsPosOf n mCap base z₆ i = if i = eid then x.regs nsMCur else nsPosOf n mCap base x i :=
    (hm6_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans (hpos1 i)
  obtain ⟨hinj', hcard'⟩ := nsInsert_handles_inj_card eid e hG heid_none he_notmem
  refine ⟨hinj', hmc6.trans hcard'.symm,
    fun i hi => by
      rw [hmc6] at hi
      rw [hact_z6 i (by omega)]
      split_ifs
      · exact heid_lt
      · exact hG.act_lt i (by omega),
    fun i hi => ?_, fun i hi => ?_, fun i e' he' => ?_,
    fun u => (hm6_to_1 _ (Or.inr (Or.inl (by have := u.isLt; omega)))).trans
      ((hm1_o _ (Or.inr (Or.inl (by have := u.isLt; omega)))).trans (hG.vfree_eq u)),
    ⟨_, hdll_a6, fun v => by
      rw [hdeg_z6 v, hDeg v]
      by_cases h1 : v = e.hi
      · subst h1
        simp [hne_lh.symm]
      · by_cases h2 : v = e.lo
        · subst h2
          simp [h1]
        · simp [h1, h2]⟩,
    ⟨fl₅, hdll_f6⟩⟩
  · rw [hmc6] at hi
    by_cases him : i = x.regs nsMCur
    · subst him
      have hact_m : nsActOf n base z₆ (x.regs nsMCur) = eid.val := by
        rw [hact_z6 _ hmc_lt]
        simp
      have heid_i : (⟨nsActOf n base z₆ (x.regs nsMCur), hact_m.symm ▸ heid_lt⟩ : Fin mCap) = eid :=
        Fin.ext hact_m
      have hp_eid : nsPosOf n mCap base z₆ eid = x.regs nsMCur := by simpa using hpos_z6 eid
      exact ⟨by simp [heid_i], heid_i.symm ▸ hp_eid⟩
    · have hi0 : i < x.regs nsMCur := by omega
      have hact_i : nsActOf n base z₆ i = nsActOf n base x i := by
        rw [hact_z6 i (by omega)]
        simp [him]
      have heid_i : (⟨nsActOf n base z₆ i, hact_i.symm ▸ hG.act_lt i hi0⟩ : Fin mCap) =
          ⟨nsActOf n base x i, hG.act_lt i hi0⟩ := Fin.ext hact_i
      have hne_eid : (⟨nsActOf n base x i, hG.act_lt i hi0⟩ : Fin mCap) ≠ eid := fun he => by
        have := (hG.act_mem i hi0).left
        rw [he, heid_none] at this
        simp at this
      refine ⟨heid_i.symm ▸ by simp [hne_eid, (hG.act_mem i hi0).left], ?_⟩
      rw [heid_i, hpos_z6]
      simpa [hne_eid] using (hG.act_mem i hi0).right
  · by_cases hie : i = eid
    · subst hie
      have hp : nsPosOf n mCap base z₆ i = x.regs nsMCur := by simpa using hpos_z6 i
      have ha : nsActOf n base z₆ (x.regs nsMCur) = i.val := by simpa using hact_z6 _ hmc_lt
      exact ⟨by omega, hp.symm ▸ ha⟩
    · simp only [Function.update_of_ne hie] at hi
      obtain ⟨hplt, haeq⟩ := hG.pos_mem i hi
      have hp : nsPosOf n mCap base z₆ i = nsPosOf n mCap base x i := by
        simpa [hie] using hpos_z6 i
      refine ⟨by omega, ?_⟩
      rw [hp, hact_z6 _ (by omega)]
      simpa [show nsPosOf n mCap base x i ≠ x.regs nsMCur by omega] using haeq
  · by_cases hie : i = eid
    · subst hie
      simp only [Function.update_self, Option.some.injEq] at he'
      subst he'
      refine ⟨(hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans
          (by simpa [nsHeToOf] using hto1 ⟨2 * i.val, by omega⟩),
        (hm6_to_1 _ (Or.inr (Or.inl (by omega)))).trans
          (by simpa [nsHeToOf, show 2 * i.val + 1 ≠ 2 * i.val by omega] using
            hto1 ⟨2 * i.val + 1, by omega⟩)⟩
    · simp only [Function.update_of_ne hie] at he'
      obtain ⟨h0e, h1e⟩ := hG.heTo_eq i e' he'
      have hne_v := Fin.val_ne_of_ne hie
      refine ⟨(hm6_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans (by
          change nsHeToOf n mCap base z₁ ⟨2 * i.val, by omega⟩ = e'.hi.val
          rw [hto1 ⟨2 * i.val, by omega⟩]
          simpa [show 2 * i.val ≠ 2 * eid.val by omega,
            show 2 * i.val ≠ 2 * eid.val + 1 by omega] using h0e),
        (hm6_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans (by
          change nsHeToOf n mCap base z₁ ⟨2 * i.val + 1, by omega⟩ = e'.lo.val
          rw [hto1 ⟨2 * i.val + 1, by omega⟩]
          simpa [hne_v, show 2 * i.val + 1 ≠ 2 * eid.val by omega] using h1e)⟩

private theorem nsGraphInv_mCur_lt_of_none {n mCap base : ℕ}
    {handles : Fin mCap → Option (UndirectedEdge n)} {vf : Fin n → Bool} {x : Data rNS}
    {eid : Fin mCap} (hG : NSGraphInv n mCap base handles vf x) (hnone : handles eid = none) :
    x.regs nsMCur < mCap := by
  rw [hG.mCur_eq]
  have hss : (Finset.univ.filter fun i : Fin mCap => (handles i).isSome) ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun h => by
      have hmem : eid ∈ Finset.univ.filter fun i : Fin mCap => (handles i).isSome := by
        rw [h]
        simp
      simp [hnone] at hmem
  simpa using Finset.card_lt_card hss

private theorem nsEdgeDllPair_exec {n mCap w base : ℕ} (isPush : Bool)
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles : Fin mCap → Option (UndirectedEdge n)} {vf : Fin n → Bool}
    {adjL freeL : Fin n → List (Fin (2 * mCap))} (eid : Fin mCap) (e : UndirectedEdge n)
    {x z₁ : Data rNS} (hcur : handles eid = if isPush then none else some e)
    (hb1 : z₁.Bounded w) (hbr1 : NSBaseRegs n mCap base z₁)
    (ha1_1 : z₁.regs nsArg1 = e.lo.val) (ha2_1 : z₁.regs nsArg2 = e.hi.val)
    (ht0_1 : z₁.regs nsT0 = 2 * eid.val) (ht1_1 : z₁.regs nsT1 = 2 * eid.val + 1)
    (ht3_1 : z₁.regs nsT3 = e.lo.val) (ht4_1 : z₁.regs nsT4 = 2 * eid.val)
    (hm1_x : ∀ a, (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨ base + 5 * n + 4 * mCap ≤ a →
      z₁.mem a = x.mem a)
    (hG : NSGraphInv n mCap base handles vf x)
    (hAdjDll : DLLInv n (2 * mCap) (nsAdjHeadOf n base x) (nsAdjPrevOf n mCap base x)
      (nsAdjNextOf n mCap base x) (nsAdjOwner handles) adjL)
    (hFreeDll : DLLInv n (2 * mCap) (nsFreeHeadOf n base x) (nsFreePrevOf n mCap base x)
      (nsFreeNextOf n mCap base x) (nsFreeOwner handles vf) freeL) :
    ∃ z₂ z₂' z₃ z₄ z₅ fl₅,
      ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₁ z₂
        (if isPush then 14 else 15) ∧
      ExecWithin w (ram_exact[ nsT3 ← nsArg2; nsT4 ← nsT1 ] : Code .exact rNS) z₂ z₂' 2 ∧
      ExecWithin w (if isPush then nsDllPushCode false else nsDllPopCode false) z₂' z₃
        (if isPush then 14 else 15) ∧
      ExecWithin w (if isPush then nsPushFreeLoCode else nsPopFreeLoCode) z₃ z₄ 22 ∧
      ExecWithin w (if isPush then nsPushFreeHiCode else nsPopFreeHiCode) z₄ z₅ 22 ∧
      z₅.Bounded w ∧ NSBaseRegs n mCap base z₅ ∧
      (∀ i : Fin rNS, i.val ≤ 27 → z₅.regs i = z₁.regs i) ∧
      (∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
        base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₁.mem z₅.mem ∧
      DLLInv n (2 * mCap) (nsAdjHeadOf n base z₅) (nsAdjPrevOf n mCap base z₅)
        (nsAdjNextOf n mCap base z₅)
        (nsAdjOwner (Function.update handles eid (if isPush then some e else none)))
        (Function.update (Function.update adjL e.lo
          (if isPush then ⟨2 * eid.val, by have := eid.isLt; omega⟩ :: adjL e.lo
           else (adjL e.lo).erase ⟨2 * eid.val, by have := eid.isLt; omega⟩)) e.hi
          (if isPush then ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ :: adjL e.hi
           else (adjL e.hi).erase ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩)) ∧
      DLLInv n (2 * mCap) (nsFreeHeadOf n base z₅) (nsFreePrevOf n mCap base z₅)
        (nsFreeNextOf n mCap base z₅)
        (nsFreeOwner (Function.update handles eid (if isPush then some e else none)) vf) fl₅ := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  let h0 : Fin (2 * mCap) := ⟨2 * eid.val, by omega⟩
  let h1 : Fin (2 * mCap) := ⟨2 * eid.val + 1, by omega⟩
  have h01 : h0 ≠ h1 := fun he => by
    have := congrArg Fin.val he
    dsimp [h0, h1] at this
    omega
  have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
    dsimp
    omega)
  have hAdj1 := nsAdjDll_of_mem
    (fun a ha => hm1_x a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hAdjDll
  have hFree1 := nsFreeDll_of_mem
    (fun a ha => hm1_x a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hFreeDll
  obtain ⟨z₂, z₂', z₃, h2_ex, h2'_ex, h3_ex, hb3, hr3, hm3_nonadj, hdll_a3⟩ :=
    nsAdjPair_exec isPush hSpace hVal hne_lh h01 hb1 hbr1 ha2_1 ht1_1 ht3_1 ht4_1 hAdj1
      (by cases isPush <;> simp [nsAdjOwner, h0, hcur])
      (by cases isPush <;> simp [nsAdjOwner, h1, hd, hcur])
  have hbr3 : NSBaseRegs n mCap base z₃ :=
    nsBaseRegs_of_eq hbr1 (fun i hi => hr3 i (Or.inl (by omega)))
  have hdll_f3 := nsFreeDll_of_mem
    (fun a ha => hm3_nonadj a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)) hFree1
  have ha1_3 : z₃.regs nsArg1 = e.lo.val := (hr3 nsArg1 (Or.inl (by decide))).trans ha1_1
  have ha2_3 : z₃.regs nsArg2 = e.hi.val := (hr3 nsArg2 (Or.inl (by decide))).trans ha2_1
  obtain ⟨z₄, fl₄, h4_ex, hb4, hr4, hm4, hdll_f4⟩ :=
    nsFreeEndpt_exec isPush true hSpace hVal (vSelf := e.lo) (vOther := e.hi) (hNod := h1)
      (vfSelf := vf e.lo) hb3 hbr3 ha1_3 ha2_3
      ((hr3 nsT1 (Or.inr (Or.inr rfl))).trans ht1_1)
      ((hm3_nonadj _ (Or.inr (Or.inl (by omega)))).trans
        ((hm1_x _ (Or.inl (by omega))).trans (hG.vfree_eq e.lo))) hdll_f3
      (fun hv => by cases isPush <;> simp [nsFreeOwner, h1, hd, hcur, hv])
  have hbr4 : NSBaseRegs n mCap base z₄ :=
    nsBaseRegs_of_eq hbr3 (fun i hi => hr4 i (Or.inl (by omega)))
  obtain ⟨z₅, fl₅, h5_ex, hb5, hr5, hm5, hdll_f5⟩ :=
    nsFreeEndpt_exec isPush false hSpace hVal (vSelf := e.hi) (vOther := e.lo) (hNod := h0)
      (vfSelf := vf e.hi) hb4 hbr4
      ((hr4 nsArg2 (Or.inl (by decide))).trans ha2_3)
      ((hr4 nsArg1 (Or.inl (by decide))).trans ha1_3)
      ((hr4 nsT0 (Or.inr (Or.inl rfl))).trans ((hr3 nsT0 (Or.inr (Or.inl rfl))).trans ht0_1))
      ((hm4 _ (Or.inr (Or.inl (by omega)))).trans
        ((hm3_nonadj _ (Or.inr (Or.inl (by omega)))).trans
          ((hm1_x _ (Or.inl (by omega))).trans (hG.vfree_eq e.hi)))) hdll_f4
      (fun hv => by
        cases isPush <;> cases vf e.lo <;>
          simp [Function.update_of_ne h01, nsFreeOwner, h0, hcur, hv])
  have hadj_own := nsAdjOwner_update handles eid (if isPush then some e else none)
  have hfree_own := nsFreeOwner_update handles vf eid e isPush hcur
  refine ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5,
    nsBaseRegs_of_eq hbr4 (fun i hi => hr5 i (Or.inl (by omega))),
    fun i hi => (hr5 i (Or.inl hi)).trans ((hr4 i (Or.inl hi)).trans (hr3 i (Or.inl hi))),
    nsMem_frame_adj_free2 hm3_nonadj hm4 hm5,
    esModifies_trans (nsMod_dll false hm3_nonadj)
      (esModifies_trans (nsMod_dll true hm4) (nsMod_dll true hm5)),
    nsAdjDll_of_mem (fun a ha =>
      (hm5 a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)).trans
        (hm4 a (by rcases ha with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega)))
      (by
        rw [← hadj_own]
        cases isPush <;> simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_some,
          Option.map_none, h0, h1, Function.update_of_ne hne_lh.symm] using hdll_a3),
    by
      rw [← hfree_own]
      cases isPush <;> simpa only [Bool.false_eq_true, ↓reduceIte, h0, h1] using hdll_f5⟩

private theorem nsInsertEdgeCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n)
    (hinv : NSInv n mCap w base s x) (hval : dynamicMatchingValid s (.insertEdge eid e))
    (ha0 : x.regs nsArg0 = eid.val) (ha1 : x.regs nsArg1 = e.lo.val)
    (ha2 : x.regs nsArg2 = e.hi.val) : ∃ y s' t, ExecWithin w nsInsertEdgeCode x y t ∧
    s'.handles = Function.update s.handles eid (some e) ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + 3 + neimanSolomonPotential y ≤
    neimanSolomonCharge s (.insertEdge eid e) + neimanSolomonPotential x := by
  obtain ⟨hb, hbr, hdel, hle1, hle2, hG, hM, hdeg_free⟩ := hinv
  obtain ⟨heid_none, he_notmem⟩ := hval
  let handles' := Function.update s.handles eid (some e)
  have hmc_eq_card : x.regs nsMCur = s.edgeSet.card := nsEdgeSet_card_eq_mCur hG
  have hmc_lt : x.regs nsMCur < mCap := nsGraphInv_mCur_lt_of_none hG heid_none
  obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
  obtain ⟨freeL, hFreeDll⟩ := hG.free_dll
  obtain ⟨z₁, h1_ex, hb1, hr1, hmc1, ht0_1, ht1_1, ht3_1, ht4_1, hdeg1, hact1, hpos1, hto1, hm1_o,
    hmod1⟩ := nsInsertPreCode_exec hSpace hVal eid e hb hbr ha0 ha1 ha2 hmc_lt
      ((nsGraphInv_deg_le hG e.lo).trans (by omega))
      ((nsGraphInv_deg_le hG e.hi).trans (by omega))
  have hbr1 : NSBaseRegs n mCap base z₁ :=
    nsBaseRegs_of_eq hbr (fun i hi => hr1 i (by omega) (nsReg_ne hi (by decide)))
  obtain ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5, hbr5, hr51, hm5_to_1,
    hmod_15, hdll_a5, hdll_f5⟩ :=
    nsEdgeDllPair_exec true hSpace hVal eid e heid_none hb1 hbr1
      ((hr1 nsArg1 (by decide) (by decide)).trans ha1)
      ((hr1 nsArg2 (by decide) (by decide)).trans ha2) ht0_1 ht1_1 ht3_1 ht4_1
      (fun a ha => hm1_o a (Or.inr ha)) hG hAdjDll hFreeDll
  have hreg5 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMCur) : z₅.regs i = x.regs i :=
    (hr51 i hi).trans (hr1 i hi hne)
  have hmc5 : z₅.regs nsMCur = x.regs nsMCur + 1 := (hr51 nsMCur (by decide)).trans hmc1
  have hme5 : z₅.regs nsMEpoch = x.regs nsMEpoch := hreg5 nsMEpoch (by decide) (by decide)
  have hdl5 : z₅.regs nsDelta = x.regs nsDelta := hreg5 nsDelta (by decide) (by decide)
  obtain ⟨z₆, h6_ex, hb6, hm6, hbr6, hmc6, hmt6, hdel6, hdel_mono, hle1_6, hle2_6, hpot6, harg6⟩ :=
    nsUpdateEpochGrowCode_exec hVal hb5 hbr5 (by omega)
      (hdl5.trans (hdel.trans (by rw [hme5]))) (by omega) (by omega)
  have hm6_to_1 (a : ℕ) (ha : a < base + 2 * n ∨
      (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨ base + 5 * n + 12 * mCap ≤ a) :
      z₆.mem a = z₁.mem a := (congrFun hm6 a).trans (hm5_to_1 a ha)
  have hdeg_z6 (v : Fin n) : nsDegOf n base z₆ v =
      nsDegOf n base x v + if v = e.lo ∨ v = e.hi then 1 else 0 :=
    (hm6_to_1 _ (Or.inl (by linarith [v.isLt]))).trans (hdeg1 v)
  have hG6 := nsInsert_graphInv eid e hG heid_none he_notmem hmc_lt (hmc6.trans hmc5) hm1_o hm6_to_1
    hact1 hpos1 hto1 hDeg hdeg_z6
    (nsAdjDll_of_mem (fun a _ => congrFun hm6 a) (by simpa only [↓reduceIte] using hdll_a5))
    (nsFreeDll_of_mem (fun a _ => congrFun hm6 a) (by simpa only [↓reduceIte] using hdll_f5))
  have hM6 : NSMateInv n mCap base handles' s.mate z₆ :=
    ⟨fun u => (hm6_to_1 _ (Or.inl (by linarith [u.isLt]))).trans
        ((hm1_o _ (Or.inl (by linarith [u.isLt]))).trans (hM.mate_eq u)),
     (congrArg (2 * ·)
        (hmt6.trans (hreg5 nsMatchCnt (by decide) (by decide)))).trans hM.matchCnt_eq,
     hM.mate_symm, hM.mate_irrefl, fun u v hlt huv => by
       obtain ⟨i, hi⟩ := hM.mate_mem u v hlt huv
       have hne : i ≠ eid := fun he => by
         rw [he, heid_none] at hi
         cases hi
       exact ⟨i, by simp [handles', hne, hi]⟩⟩
  have hmod_x6 : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₆.mem :=
    esModifies_trans hmod1 (esModifies_trans hmod_15 (hm6.symm ▸ Modifies.refl _ _))
  have hpot_x6 : neimanSolomonPotential z₆ ≤ neimanSolomonPotential x + nsPotConst :=
    hpot6.trans (by
      simp only [neimanSolomonPotential, hmc5, hme5]
      unfold nsPotConst
      split_ifs <;> omega)
  have hdel6_bound : z₆.regs nsDelta ≤ 2 * Nat.sqrt (2 * s.edgeSet.card + 2) + 3 := by
    rw [hdel6]
    have hbd := nsDelta_le_sqrt_bound (mEpoch := z₆.regs nsMEpoch) (mCard := s.edgeSet.card + 1)
      (by omega)
    simpa [Nat.mul_add] using hbd
  have hdel_le6 : x.regs nsDelta ≤ z₆.regs nsDelta := hdl5 ▸ hdel_mono
  obtain ⟨y, s', t_p, hp_ex, hs'h, hs'inv, hmod_p, ht_p, hpot_p⟩ :=
    nsInsertPostCode_exec hSpace hVal hb6 hbr6 hdel6 hle1_6 hle2_6 hG6 hM6
      ((harg6 nsArg1 (Or.inr (Or.inl rfl))).trans
        ((hreg5 nsArg1 (by decide) (by decide)).trans ha1))
      ((harg6 nsArg2 (Or.inr (Or.inr rfl))).trans
        ((hreg5 nsArg2 (by decide) (by decide)).trans ha2))
      (fun f hf hfl hfh => by
        have h1 := hdeg_z6 f
        simp only [hfl, hfh, or_self, ↓reduceIte, Nat.add_zero] at h1
        have h2 := hdeg_free f hf
        omega)
      (fun f hf _ => by
        have h1 := hdeg_z6 f
        have h2 := hdeg_free f hf
        split_ifs at h1
        omega)
  have hall_ex : ExecWithin w nsInsertEdgeCode x y
      (21 + (14 + (2 + (14 + (22 + (22 + ((7 * Nat.sqrt (2 * z₅.regs nsMCur) + 14) + t_p))))))) :=
    h1_ex.seq (h2_ex.seq (by
      simpa [appendCode] using
        execWithin_append h2'_ex (h3_ex.seq (h4_ex.seq (h5_ex.seq (h6_ex.seq hp_ex))))))
  have hsq_z5 : Nat.sqrt (2 * z₅.regs nsMCur) ≤ Nat.sqrt (2 * s.edgeSet.card + 2) := by
    rw [hmc5, hmc_eq_card, Nat.mul_add]
  refine ⟨y, s', _, hall_ex, hs'h, hs'inv, esModifies_trans hmod_x6 hmod_p, ?_⟩
  unfold nsPotConst at hpot_x6
  dsimp only [neimanSolomonCharge]
  omega
private theorem nsDeletePreCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {x : Data rNS} (eid : Fin mCap) (e : UndirectedEdge n) (pos : ℕ) (lastEid : Fin mCap)
    (hb : x.Bounded w) (hbr : NSBaseRegs n mCap base x)
    (ha0 : x.regs nsArg0 = eid.val) (hmc_pos : 0 < x.regs nsMCur) (hmc_le : x.regs nsMCur ≤ mCap)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hto0 : nsHeToOf n mCap base x ⟨2 * eid.val, by omega⟩ = e.hi.val)
    (hto1 : nsHeToOf n mCap base x ⟨2 * eid.val + 1, by omega⟩ = e.lo.val)
    (hlo_d : 0 < nsDegOf n base x e.lo) (hhi_d : 0 < nsDegOf n base x e.hi) :
    ∃ z₁, ExecWithin w nsDeletePreCode x z₁ 25 ∧ z₁.Bounded w ∧
    (∀ i : Fin rNS, i.val ≤ 25 → i ≠ nsMCur → z₁.regs i = x.regs i) ∧
    z₁.regs nsMCur = x.regs nsMCur - 1 ∧ z₁.regs nsArg1 = e.lo.val ∧ z₁.regs nsArg2 = e.hi.val ∧
    z₁.regs nsT0 = 2 * eid.val ∧ z₁.regs nsT1 = 2 * eid.val + 1 ∧
    z₁.regs nsT3 = e.lo.val ∧ z₁.regs nsT4 = 2 * eid.val ∧ (∀ v : Fin n, nsDegOf n base z₁ v =
    nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0) ∧
    (∀ i < x.regs nsMCur - 1, nsActOf n base z₁ i =
    if i = pos then lastEid.val else nsActOf n base x i) ∧
    (∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
    if i = lastEid then pos else nsPosOf n mCap base x i) ∧
    (∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
    base + 5 * n + 2 * mCap ≤ a → z₁.mem a = x.mem a) ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem z₁.mem := by
  have ⟨heid_lt, hlo_lt, hhi_lt, hlast_lt, hne_lh⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨eid.isLt, e.lo.isLt, e.hi.isLt, lastEid.isLt, ne_of_lt e.lt⟩
  have h2e : eid.val + eid.val = 2 * eid.val := by omega
  have hto0' : x.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val)) = e.hi.val := h2e.symm ▸ hto0
  have hto1' : x.mem (base + 5 * n + 2 * mCap + (eid.val + eid.val + 1)) = e.lo.val := by
    rw [h2e]
    exact hto1
  refine WP.exists_execWithin (WP.bounded hb ?_)
  wram_exec [nsDeletePreCode, hbr.regs_oneP, hbr.regs_heToBase, hbr.regs_posBase,
    hbr.regs_actBase, hbr.regs_degBase, ha0, hto0', hto1',
    show x.mem (base + 5 * n + mCap + eid.val) = pos from hpos_eq,
    show x.mem (base + 5 * n + (x.regs nsMCur - 1)) = lastEid.val from hlast_eq]
  · intro hby
    refine ⟨le_rfl, hby, fun i hi hne => by
        simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg1),
          Data.set_regs_of_ne (nsReg_ne hi (by decide) : i ≠ nsArg2), nsSet_regs_of_gt],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [h2e], by wram_simp [h2e],
      by wram_simp, by wram_simp [h2e], fun v => ?_, fun i hi => ?_, fun i => ?_,
      fun a ha => by rcases ha with ha | ⟨h1, h2⟩ | ha <;> wram_simp,
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
        wram_simp⟩
    · refine (nsDegOf_update_pair (e := e) (f := (· - 1)) (x := x)
        (by have := Fin.val_ne_of_ne hne_lh; wram_simp)
        (by have := Fin.val_ne_of_ne hne_lh.symm; wram_simp)
        (fun u h1 h2 => by
          have h1' := Fin.val_ne_of_ne h1
          have h2' := Fin.val_ne_of_ne h2
          wram_simp [h1', h2']) v).trans (by split_ifs <;> omega)
    · by_cases h : i = pos
      · subst h
        simp only [↓reduceIte, nsActOf]
        wram_simp
      · simp only [h, ↓reduceIte, nsActOf]
        wram_simp
    · by_cases h : i = lastEid
      · subst h
        simp only [↓reduceIte, nsPosOf]
        wram_simp
      · have := Fin.val_ne_of_ne h
        simp only [h, ↓reduceIte, nsPosOf]
        wram_simp
  all_goals first | (change 1 ≤ nsDegOf n base x e.lo; omega)
                  | (change 1 ≤ nsDegOf n base x e.hi; omega)

private theorem nsDelete_handles_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    {i : Fin mCap} {e' : UndirectedEdge n}
    (hi : Function.update s.handles eid none i = some e') :
    s.handles i = some e' ∧ e' ≠ e := by
  by_cases hie : i = eid
  · subst hie
    simp at hi
  · simp only [Function.update_of_ne hie] at hi
    exact ⟨hi, fun he => hie (s.handles_inj i eid e (he ▸ hi) heid_some)⟩

private theorem nsDelete_len1_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    (vf : Fin n → Bool) (hsub : ∀ v, vf v = true → s.mate v = none)
    (a b : Fin n) (hab : a ≠ b) (ha : vf a = true) (hb : vf b = true) :
    ¬∃ i, Function.update s.handles eid none i = some (UndirectedEdge.mkUnordered a b hab) := by
  rintro ⟨i, hi⟩
  obtain ⟨his, _⟩ := nsDelete_handles_sub heid_some hi
  have h1 := s.no_len1_aug _ ((s.mem_edgeSet_iff _).mpr ⟨i, his⟩)
  have hma := hsub a ha
  have hmb := hsub b hb
  simp only [UndirectedEdge.mkUnordered] at h1
  split_ifs at h1 <;> simp [hma, hmb] at h1

private theorem nsDelete_len3_sub {n mCap : ℕ} {s : DynamicMatchingHandleState n mCap}
    {eid : Fin mCap} {e : UndirectedEdge n} (heid_some : s.handles eid = some e)
    (m : Fin n → Option (Fin n)) (vf : Fin n → Bool)
    (hm : ∀ u v, m u = some v → s.mate u = some v) (hfv_s : ∀ v, vf v = true → s.mate v = none)
    (a b : Fin n) (hab : m a = some b) (fu fv : Fin n) (hne : fu ≠ fv)
    (hfu : vf fu = true) (hfv : vf fv = true)
    (h1 : min fu a < max fu a)
    (hm1 : ∃ i, Function.update s.handles eid none i = some ⟨min fu a, max fu a, h1⟩)
    (h2 : min fv b < max fv b) :
    ¬∃ i, Function.update s.handles eid none i = some ⟨min fv b, max fv b, h2⟩ := by
  rintro ⟨i2, hi2⟩
  obtain ⟨i1, hi1⟩ := hm1
  exact s.no_len3_aug a b (hm a b hab) fu fv hne (Option.isNone_iff_eq_none.mpr (hfv_s fu hfu))
    (Option.isNone_iff_eq_none.mpr (hfv_s fv hfv))
    h1 ((s.mem_edgeSet_iff _).mpr ⟨i1, (nsDelete_handles_sub heid_some hi1).left⟩)
    h2 ((s.mem_edgeSet_iff _).mpr ⟨i2, (nsDelete_handles_sub heid_some hi2).left⟩)

private theorem nsDeleteUnmatch_settle_hi_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {handles' : Fin mCap → Option (UndirectedEdge n)}
    {m6a : Fin n → Option (Fin n)} {vf6a : Fin n → Bool} {rp6a : Finset (Fin n)}
    {e : UndirectedEdge n} {z₅ z6a : Data rNS}
    (hA6a : NSActiveInv n mCap w base handles' m6a vf6a rp6a z6a)
    (hsub6a : rp6a ⊆ {e.hi}) (hvf6a_rp : ∀ p ∈ ({e.hi} : Finset (Fin n)), vf6a p = false)
    (hmc_le : z₅.regs nsMCur ≤ mCap) (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hmc6a' : z6a.regs nsMCur = z₅.regs nsMCur) (hme6a' : z6a.regs nsMEpoch = z₅.regs nsMEpoch)
    (hdl6a' : z6a.regs nsDelta = z₅.regs nsDelta) (ha2_6a : z6a.regs nsArg2 = e.hi.val)
    (hfd6a : ∀ f, vf6a f = true → nsDegOf n base z6a f ≤ 2 * z6a.regs nsDelta)
    (hmod56a : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z6a.mem) :
    WP w (ram_exact[
        nsT6 ← nsMateBase + nsArg2; nsT2 ← *nsT6;
        if nsT2 = nsZeroP then [ nsT0 ← nsArg2; ⟪nsSettleCode⟫ ] else [ nsT6 ← nsZeroP ] ])
      z6a fun z₇ t₂ => ∃ m₇ vf₇,
        NSActiveInv n mCap w base handles' m₇ vf₇ ∅ z₇ ∧
        z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
        z₇.regs nsDelta = z₅.regs nsDelta ∧
        (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
        Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
        t₂ ≤ 151 * z₅.regs nsDelta + 135 := by
  have hbr6a := hA6a.right.left
  have hhi_lt := e.hi.isLt
  refine WP.bounded hA6a.left ?_
  cases hmhi : m6a e.hi with
  | none =>
    have hrp_eq : rp6a = insert e.hi ∅ := by
      by_cases hmem : e.hi ∈ rp6a
      · exact Finset.Subset.antisymm hsub6a (Finset.singleton_subset_iff.mpr hmem)
      · exfalso
        have hvf_hi : vf6a e.hi = true :=
          (hA6a.right.right.right.right.right.right.left e.hi).mpr ⟨hmhi, hmem⟩
        rw [hvf6a_rp e.hi (Finset.mem_singleton_self e.hi)] at hvf_hi
        cases hvf_hi
    have hmh_m : z6a.mem (base + e.hi.val) = 0 := by
      simpa [nsMateOf, hmhi] using hA6a.right.right.right.right.right.left.mate_eq e.hi
    wram_exec [hbr6a.regs_mateBase, hbr6a.regs_zeroP, ha2_6a, hmh_m]
    · refine WP.name fun z6b hz6b => ?_
      obtain ⟨hbz6b, hm6b, hreg6b⟩ := nsScratch3_props hA6a.left
        (hSpace.of_le (by unfold neimanSolomonSpace; omega))
        (hVal.of_le (by omega)) (hVal.of_le (by omega)) hz6b
      have hA6b : NSActiveInv n mCap w base handles' m6a vf6a (insert e.hi ∅) z6b :=
        nsActiveInv_of_mem_eq (hrp_eq ▸ hA6a) hbz6b (fun i hi => hreg6b i (by omega)) hm6b
      have hme6b : z6b.regs nsMEpoch = z₅.regs nsMEpoch :=
        (hreg6b nsMEpoch (by decide)).trans hme6a'
      have hdl6b : z6b.regs nsDelta = z₅.regs nsDelta := (hreg6b nsDelta (by decide)).trans hdl6a'
      obtain ⟨z₇, m₇, vf₇, rp₇, hsub7, hs2_ex, hA₇, hFr7, hvf7, _⟩ :=
        nsSettleCode_exec hSpace hVal (degB := 2 * z₅.regs nsDelta) hA6b (by simp)
          (hz6b.symm ▸ by wram_simp [ha2_6a]) (by omega)
          (fun f hf => (congrFun hm6b _).trans_le (hdl6a' ▸ hfd6a f hf))
          (fun p hp => absurd hp (Finset.notMem_empty p))
      have hrp7 : rp₇ = ∅ := Finset.subset_empty.mp hsub7
      subst hrp7
      refine WP.of_execWithin hs2_ex fun _ =>
        ⟨m₇, vf₇, hA₇, hFr7.mCur_eq.trans ((hreg6b nsMCur (by decide)).trans hmc6a'),
          hFr7.mEpoch_eq.trans hme6b, hFr7.delta_eq.trans hdl6b,
          fun f hf => by
            rcases hvf7 f hf with h1 | hle
            · rw [hFr7.deg_eq f, hFr7.delta_eq, hreg6b nsDelta (by decide),
                show nsDegOf n base z6b f = nsDegOf n base z6a f from congrFun hm6b _]
              exact hfd6a f h1
            · exact hle,
          esModifies_trans hmod56a (hm6b ▸ hFr7.mod), by omega⟩
  | some w_hi =>
    have hrp_empty : rp6a = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      have hpe : p = e.hi := Finset.mem_singleton.mp (hsub6a hp)
      subst hpe
      have hmn := hA6a.right.right.right.right.right.right.right.left e.hi hp
      rw [hmhi] at hmn
      cases hmn
    subst hrp_empty
    wram_exec [hbr6a.regs_mateBase, hbr6a.regs_zeroP, ha2_6a,
      hA6a.right.right.right.right.right.left.mem_ne_zero_of_some hmhi]
    · intro hby
      let z₇ := ((z6a.set nsT6 (base + e.hi.val)).set nsT2 (z6a.mem (base + e.hi.val))).set nsT6 0
      have hreg7 (i : Fin rNS) (hi : i.val ≤ 27) : z₇.regs i = z6a.regs i := by
        simp (disch := first | decide | omega) only [z₇, nsSet_regs_of_gt]
      exact ⟨m6a, vf6a, nsActiveInv_of_mem_eq hA6a hby (fun i hi => hreg7 i (by omega)) rfl,
        (hreg7 nsMCur (by decide)).trans hmc6a', (hreg7 nsMEpoch (by decide)).trans hme6a',
        (hreg7 nsDelta (by decide)).trans hdl6a',
        fun f hf => (hreg7 nsDelta (by decide)).symm ▸ hfd6a f hf, hmod56a, by omega⟩

private theorem nsDeleteUnmatch_pre_activeInv {n mCap w base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n}
    {z₅ z₆ : Data rNS} (heid_some : s.handles eid = some e) (hmat : s.mate e.lo = some e.hi)
    (hbz6 : z₆.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (hreg6 : ∀ i : Fin rNS, i.val ≤ 27 → i ≠ nsMatchCnt → z₆.regs i = z₅.regs i)
    (hmt6 : z₆.regs nsMatchCnt = z₅.regs nsMatchCnt - 1)
    (hmlo : z₆.mem (base + e.lo.val) = 0) (hmhi : z₆.mem (base + e.hi.val) = 0)
    (hm_other : ∀ v : Fin n, v ≠ e.lo → v ≠ e.hi →
      z₆.mem (base + v.val) = z₅.mem (base + v.val))
    (hm_hi : ∀ a, base + n ≤ a → z₆.mem a = z₅.mem a) :
    NSActiveInv n mCap w base (Function.update s.handles eid none)
      (Function.update (Function.update s.mate e.lo none) e.hi none)
      (fun u => (s.mate u).isNone) (insert e.lo {e.hi}) z₆ := by
  let handles' := Function.update s.handles eid none
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  let m6 := Function.update (Function.update s.mate e.lo none) e.hi none
  have hne_lh : e.lo ≠ e.hi := ne_of_lt e.lt
  have hhi_m : s.mate e.hi = some e.lo := s.mate_symm e.lo e.hi hmat
  have hM5 : NSMateInv n mCap base s.handles s.mate z₅ :=
    ⟨hM_mem, hM_cnt, s.mate_symm, s.mate_irrefl,
     fun u v hlt huv => (s.mem_edgeSet_iff _).mp (s.mate_mem_edges u v hlt huv)⟩
  have hM6s := nsUnmatch_mateInv (y := z₆) hmat hM5 hmt6 hmlo hmhi hm_other
  have hM6 : NSMateInv n mCap base handles' m6 z₆ :=
    ⟨hM6s.mate_eq, hM6s.matchCnt_eq, hM6s.mate_symm, hM6s.mate_irrefl, fun u v hlt huv => by
      obtain ⟨i, hi⟩ := hM6s.mate_mem u v hlt huv
      have hie : i ≠ eid := fun he => by
        rw [he, heid_some, Option.some.injEq] at hi
        have hl : u = e.lo := (congrArg UndirectedEdge.lo hi).symm
        subst hl
        simp [m6, hne_lh] at huv
      exact ⟨i, by simp [handles', hie, hi]⟩⟩
  exact nsActiveInv_mk hbz6 hbr5 hdel5 hle1_5
    (fun i hi => hreg6 i (by omega) (nsReg_ne hi (by decide)))
    (nsGraphInv_of_mem (hreg6 nsMCur (by decide) (by decide)) (fun a h1 _ => hm_hi a h1) hG5) hM6
    (fun v => by
      by_cases h1 : v = e.hi
      · subst h1
        simp [hhi_m]
      · by_cases h2 : v = e.lo
        · subst h2
          simp [hmat]
        · simp [h1, h2, Option.isNone_iff_eq_none])
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | h2
      · simp [hne_lh]
      · rw [Finset.mem_singleton.mp h2]
        simp)
    (nsDelete_len1_sub heid_some vf0 (fun v hv => Option.isNone_iff_eq_none.mp hv))
    (nsDelete_len3_sub heid_some m6 vf0 (fun u v huv => by
      by_cases h1 : u = e.hi
      · subst h1
        simp [m6] at huv
      · by_cases h2 : u = e.lo
        · subst h2
          simp [m6, h1] at huv
        · simp only [m6, Function.update_of_ne h1, Function.update_of_ne h2] at huv
          exact huv)
      (fun v hv => Option.isNone_iff_eq_none.mp hv))

private theorem nsDeleteUnmatch_matched_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₅ : Data rNS}
    (heid_some : s.handles eid = some e) (hmat : s.mate e.lo = some e.hi)
    (hb5 : z₅.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (ha1_5 : z₅.regs nsArg1 = e.lo.val) (ha2_5 : z₅.regs nsArg2 = e.hi.val)
    (hdeg_free5 : ∀ f, s.mate f = none → nsDegOf n base z₅ f ≤ 2 * z₅.regs nsDelta) :
    WP w nsDeleteUnmatchCode z₅ fun z₇ t₁ => ∃ m₇ vf₇,
      NSActiveInv n mCap w base (Function.update s.handles eid none) m₇ vf₇ ∅ z₇ ∧
      z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
      z₇.regs nsDelta = z₅.regs nsDelta ∧
      (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
      t₁ ≤ 310 * z₅.regs nsDelta + 280 := by
  let handles' := Function.update s.handles eid none
  have ⟨hlo_lt, hhi_lt, hne_lh⟩ : _ ∧ _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt, ne_of_lt e.lt⟩
  have hmc_le : z₅.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG5
  have hmt_pos : 0 < z₅.regs nsMatchCnt := by
    have hmem : e.lo ∈ Finset.univ.filter fun u : Fin n => (s.mate u).isSome := by simp [hmat]
    have := Finset.card_pos.mpr ⟨e.lo, hmem⟩
    omega
  have hmlo_eq : z₅.mem (base + e.lo.val) = e.hi.val + 1 := by
    simpa [nsMateOf, hmat] using hM_mem e.lo
  have hno_e : ∀ hne : e.hi ≠ e.lo,
      ¬∃ i, handles' i = some (UndirectedEdge.mkUnordered e.hi e.lo hne) := by
    rintro hne ⟨i, hi⟩
    refine (nsDelete_handles_sub heid_some hi).right ?_
    rcases e with ⟨lo, hi', hlt⟩
    simp only [UndirectedEdge.mkUnordered, not_lt.mpr hlt.le, ↓reduceDIte]
  refine WP.bounded hb5 ?_
  wram_exec [nsDeleteUnmatchCode, hbr5.regs_mateBase, hbr5.regs_oneP, hbr5.regs_zeroP, ha1_5,
    ha2_5, hmlo_eq]
  · refine WP.name fun z₆ hz₆ => ?_
    have hbz6 : z₆.Bounded w := by
      subst hz₆
      wram_bounded
      all_goals first | exact hSpace.of_le (by unfold neimanSolomonSpace; omega)
                      | exact (hb5.left nsMatchCnt).of_le (Nat.sub_le _ _)
    have hreg6 (i : Fin rNS) (hi : i.val ≤ 27) (hne : i ≠ nsMatchCnt) : z₆.regs i = z₅.regs i := by
      subst hz₆
      simp (disch := first | decide | omega) only [Data.write_regs, Data.set_regs_of_ne hne,
        nsSet_regs_of_gt]
    have hA6 := nsDeleteUnmatch_pre_activeInv heid_some hmat hbz6 hbr5 hdel5 hle1_5 hG5 hM_mem
      hM_cnt hreg6 (hz₆.symm ▸ by wram_simp)
      (hz₆.symm ▸ by
        have := Fin.val_ne_of_ne hne_lh
        wram_simp)
      (hz₆.symm ▸ by wram_simp)
      (fun v h1 h2 => by
        have h1' := Fin.val_ne_of_ne h1
        have h2' := Fin.val_ne_of_ne h2
        subst hz₆
        wram_simp [h1', h2'])
      (fun a ha => by
        subst hz₆
        wram_simp)
    have hmod56 : Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₆.mem :=
      fun a ha => by
        simp only [Block.mem_footprint, Block.Owns, neimanSolomonSpace] at ha
        subst hz₆
        wram_simp
    have hdeg6 (f : Fin n) : nsDegOf n base z₆ f = nsDegOf n base z₅ f := by
      subst hz₆
      simp only [nsDegOf]
      wram_simp
    have hme6 : z₆.regs nsMEpoch = z₅.regs nsMEpoch := hreg6 nsMEpoch (by decide) (by decide)
    have hdl6 : z₆.regs nsDelta = z₅.regs nsDelta := hreg6 nsDelta (by decide) (by decide)
    obtain ⟨z6a, m6a, vf6a, rp6a, hsub6a, hs1_ex, hA6a, hFr6a, hvf6a, hvf6a_rp⟩ :=
      nsSettleCode_exec hSpace hVal (degB := 2 * z₅.regs nsDelta) hA6 (by simp [hne_lh])
        (hz₆.symm ▸ by wram_simp) (by omega)
        (fun f hf => (hdeg6 f).trans_le (hdeg_free5 f (Option.isNone_iff_eq_none.mp hf)))
        (fun p hp hne => by
          obtain rfl := Finset.mem_singleton.mp hp
          exact hno_e hne)
    have hdl6a' : z6a.regs nsDelta = z₅.regs nsDelta := hFr6a.delta_eq.trans hdl6
    refine WP.of_execWithin hs1_ex
      ((nsDeleteUnmatch_settle_hi_exec hSpace hVal hA6a hsub6a hvf6a_rp hmc_le hME_le5
        (hFr6a.mCur_eq.trans (hreg6 nsMCur (by decide) (by decide)))
        (hFr6a.mEpoch_eq.trans hme6) hdl6a'
        ((hFr6a.args_eq nsArg2 (Or.inr (Or.inr rfl))).trans
          ((hreg6 nsArg2 (by decide) (by decide)).trans ha2_5))
        (fun f hf => (hvf6a f hf).elim (fun h0 => by
          rw [hFr6a.deg_eq f, hdl6a', hdeg6 f]
          exact hdeg_free5 f (Option.isNone_iff_eq_none.mp h0)) id)
        (esModifies_trans hmod56 hFr6a.mod)).mono fun _ _ ⟨m₇, vf₇, h1, h2, h3, h4, h5, h6, h7⟩ _ =>
          ⟨m₇, vf₇, h1, h2, h3, h4, h5, h6, by omega⟩)

private theorem nsDeletePostCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {eid : Fin mCap} {e : UndirectedEdge n} {z₅ : Data rNS}
    (heid_some : s.handles eid = some e) (hb5 : z₅.Bounded w) (hbr5 : NSBaseRegs n mCap base z₅)
    (hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1)
    (hle1_5 : z₅.regs nsMCur ≤ 2 * z₅.regs nsMEpoch)
    (hME_le5 : z₅.regs nsMEpoch ≤ 2 * z₅.regs nsMCur + 2)
    (hG5 : NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅)
    (hM_mem : ∀ u, nsMateOf base z₅ u = match s.mate u with | none => 0 | some v => v.val + 1)
    (hM_cnt : 2 * z₅.regs nsMatchCnt = (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card)
    (ha1_5 : z₅.regs nsArg1 = e.lo.val) (ha2_5 : z₅.regs nsArg2 = e.hi.val)
    (hdeg_free5 : ∀ f, s.mate f = none → nsDegOf n base z₅ f ≤ 2 * z₅.regs nsDelta) :
    ∃ y s' t, ExecWithin w nsDeletePostCode z₅ y t ∧
    s'.handles = Function.update s.handles eid none ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem y.mem ∧
    t + neimanSolomonPotential y ≤ 310 * z₅.regs nsDelta + 310 + neimanSolomonPotential z₅ := by
  let handles' := Function.update s.handles eid none
  let vf0 : Fin n → Bool := fun u => (s.mate u).isNone
  have ⟨hlo_lt, hhi_lt⟩ : _ ∧ _ := ⟨e.lo.isLt, e.hi.isLt⟩
  have hwp1 : WP w nsDeleteUnmatchCode z₅ fun z₇ t₁ => ∃ m₇ vf₇,
      NSActiveInv n mCap w base handles' m₇ vf₇ ∅ z₇ ∧
      z₇.regs nsMCur = z₅.regs nsMCur ∧ z₇.regs nsMEpoch = z₅.regs nsMEpoch ∧
      z₇.regs nsDelta = z₅.regs nsDelta ∧
      (∀ f, vf₇ f = true → nsDegOf n base z₇ f ≤ 2 * z₇.regs nsDelta) ∧
      Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint z₅.mem z₇.mem ∧
      t₁ ≤ 310 * z₅.regs nsDelta + 280 := by
    by_cases hmat : s.mate e.lo = some e.hi
    · exact nsDeleteUnmatch_matched_exec hSpace hVal heid_some hmat hb5 hbr5 hdel5 hle1_5 hME_le5
        hG5 hM_mem hM_cnt ha1_5 ha2_5 hdeg_free5
    · have hmlo_ne : z₅.mem (base + e.lo.val) ≠ e.hi.val + 1 := by
        have hm_eq := hM_mem e.lo
        cases hm : s.mate e.lo with
        | none =>
          simp only [nsMateOf, hm] at hm_eq
          omega
        | some v =>
          simp only [nsMateOf, hm] at hm_eq
          exact fun h => hmat
            (hm.trans (congrArg some (Fin.ext (Nat.succ.inj (hm_eq.symm.trans h)))))
      refine WP.bounded hb5 ?_
      wram_exec [nsDeleteUnmatchCode, hbr5.regs_mateBase, hbr5.regs_oneP, hbr5.regs_zeroP, ha1_5,
        ha2_5, hmlo_ne]
      · intro hby
        let z₇ := (((z₅.set nsT6 (base + e.lo.val)).set nsT2 (z₅.mem (base + e.lo.val))).set nsT3
          (e.hi.val + 1)).set nsT6 0
        have hreg7 (i : Fin rNS) (hi : i.val ≤ 27) : z₇.regs i = z₅.regs i := by
          simp (disch := first | decide | omega) only [z₇, nsSet_regs_of_gt]
        have hM7 : NSMateInv n mCap base handles' s.mate z₇ :=
          ⟨hM_mem, (congrArg (2 * ·) (hreg7 nsMatchCnt (by decide))).trans hM_cnt, s.mate_symm,
           s.mate_irrefl, fun u v hlt huv => by
             obtain ⟨i, hi⟩ := (s.mem_edgeSet_iff _).mp (s.mate_mem_edges u v hlt huv)
             have hie : i ≠ eid := fun he => by
               rw [he, heid_some, Option.some.injEq] at hi
               exact hmat (by
                 rw [congrArg UndirectedEdge.lo hi, congrArg UndirectedEdge.hi hi]
                 exact huv)
             exact ⟨i, by simp [handles', hie, hi]⟩⟩
        exact ⟨s.mate, vf0, nsActiveInv_mk hby hbr5 hdel5 hle1_5 (fun i hi => hreg7 i (by omega))
            (nsGraphInv_of_mem (hreg7 nsMCur (by decide)) (fun _ _ _ => rfl) hG5) hM7
            (fun v => by simp [vf0, Option.isNone_iff_eq_none]) (fun _ h => nomatch h)
            (nsDelete_len1_sub heid_some vf0 (fun v hv => Option.isNone_iff_eq_none.mp hv))
            (nsDelete_len3_sub heid_some s.mate vf0 (fun _ _ h => h)
              (fun v hv => Option.isNone_iff_eq_none.mp hv)),
          hreg7 nsMCur (by decide), hreg7 nsMEpoch (by decide), hreg7 nsDelta (by decide),
          fun f hf => (hreg7 nsDelta (by decide)).symm ▸
            hdeg_free5 f (Option.isNone_iff_eq_none.mp hf),
          Modifies.refl _ _, by omega⟩
  obtain ⟨z₇, t₁, h1_ex, m₇, vf₇, hA₇, hmc7, hme7, hdl7, hfd7, hmod7, ht1⟩ := hwp1
  obtain ⟨y, m', vf', t₂, h2_ex, hAy, hmcy, hle1y, hle2y, hfdy, hmody, hpoty⟩ :=
    nsShrinkRebuildCode_exec hSpace hVal hA₇ (by omega) hfd7
  obtain ⟨s', hs'h, _, hs'inv⟩ := nsActiveInv_to_state hAy hle2y
    (fun f hf => hfdy f ((hAy.right.right.right.right.right.right.left f).mpr ⟨hf, by simp⟩))
  have hpot7 : neimanSolomonPotential z₇ = neimanSolomonPotential z₅ := by
    simp [neimanSolomonPotential, hmc7, hme7]
  exact ⟨y, s', t₁ + t₂, h1_ex.seq h2_ex, hs'h, hs'inv, esModifies_trans hmod7 hmody, by
    rw [hpot7] at hpoty
    omega⟩

private theorem nsDelete_act_pos_inv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₅ : Data rNS} (eid lastEid : Fin mCap)
    (e : UndirectedEdge n) (pos : ℕ)
    (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_some : s.handles eid = some e)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hact_pos : nsActOf n base x pos = eid.val)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hlast_some : (s.handles lastEid).isSome = true)
    (hlast_pos : nsPosOf n mCap base x lastEid = x.regs nsMCur - 1)
    (hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1)
    (hact_z5 : ∀ i < x.regs nsMCur - 1, nsActOf n base z₅ i =
      if i = pos then lastEid.val else nsActOf n base x i)
    (hpos_z5 : ∀ i : Fin mCap, nsPosOf n mCap base z₅ i =
      if i = lastEid then pos else nsPosOf n mCap base x i)
    (hact_lt5 : ∀ i < z₅.regs nsMCur, nsActOf n base z₅ i < mCap) :
    (∀ i (hi : i < z₅.regs nsMCur),
      (Function.update s.handles eid none ⟨nsActOf n base z₅ i, hact_lt5 i hi⟩).isSome = true ∧
      nsPosOf n mCap base z₅ ⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ = i) ∧
    (∀ i : Fin mCap, (Function.update s.handles eid none i).isSome = true →
      nsPosOf n mCap base z₅ i < z₅.regs nsMCur ∧
      nsActOf n base z₅ (nsPosOf n mCap base z₅ i) = i.val) := by
  let handles' := Function.update s.handles eid none
  have hlast_eq_iff : lastEid = eid ↔ pos = x.regs nsMCur - 1 :=
    ⟨fun h => hpos_eq.symm.trans (h ▸ hlast_pos),
     fun h => Fin.ext (hlast_eq.symm.trans (h ▸ hact_pos))⟩
  constructor
  · intro i hi
    have hi' : i < x.regs nsMCur - 1 := hmc5 ▸ hi
    by_cases hip : i = pos
    · subst hip
      have hne_le : lastEid ≠ eid := fun h => by
        have := hlast_eq_iff.mp h
        omega
      have hact_p : nsActOf n base z₅ i = lastEid.val := by simpa using hact_z5 i hi'
      have hfin : (⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ : Fin mCap) = lastEid := Fin.ext hact_p
      have hp_last : nsPosOf n mCap base z₅ lastEid = i := by simpa using hpos_z5 lastEid
      exact ⟨hfin.symm ▸ by simpa [handles', hne_le] using hlast_some, hfin.symm ▸ hp_last⟩
    · have hi0 : i < x.regs nsMCur := by omega
      have hact_i : nsActOf n base z₅ i = nsActOf n base x i := by simpa [hip] using hact_z5 i hi'
      let a : Fin mCap := ⟨nsActOf n base x i, hG.act_lt i hi0⟩
      have hfin : (⟨nsActOf n base z₅ i, hact_lt5 i hi⟩ : Fin mCap) = a := Fin.ext hact_i
      obtain ⟨ha_some, ha_pos⟩ := hG.act_mem i hi0
      have ha_ne_e : a ≠ eid := fun h => hip (ha_pos.symm.trans ((congrArg _ h).trans hpos_eq))
      have ha_ne_l : a ≠ lastEid := fun h => by
        have : i = x.regs nsMCur - 1 := ha_pos.symm.trans ((congrArg _ h).trans hlast_pos)
        omega
      have hp_a : nsPosOf n mCap base z₅ a = i :=
        (hpos_z5 a).trans (by simpa [ha_ne_l] using ha_pos)
      exact ⟨hfin.symm ▸ by simpa [handles', ha_ne_e] using ha_some, hfin.symm ▸ hp_a⟩
  · intro i hi
    have hie : i ≠ eid := fun h => by
      subst h
      simp at hi
    simp only [Function.update_of_ne hie] at hi
    by_cases hil : i = lastEid
    · subst hil
      have hpos_lt' : pos < x.regs nsMCur - 1 := by
        have := mt hlast_eq_iff.mpr hie
        omega
      have hp : nsPosOf n mCap base z₅ i = pos := by simpa using hpos_z5 i
      have ha : nsActOf n base z₅ pos = i.val := by simpa using hact_z5 pos hpos_lt'
      exact ⟨by omega, hp.symm ▸ ha⟩
    · obtain ⟨hplt, haeq⟩ := hG.pos_mem i hi
      have hne_last : nsPosOf n mCap base x i ≠ x.regs nsMCur - 1 := fun h =>
        hil (Fin.ext (hlast_eq.symm.trans ((congrArg (nsActOf n base x) h).symm.trans haeq)).symm)
      have hne_pos : nsPosOf n mCap base x i ≠ pos := fun h =>
        hie (Fin.ext (haeq.symm.trans ((congrArg (nsActOf n base x) h).trans hact_pos)))
      have hp : nsPosOf n mCap base z₅ i = nsPosOf n mCap base x i := by
        simpa [hil] using hpos_z5 i
      refine ⟨by omega, ?_⟩
      rw [hp, hact_z5 _ (by omega)]
      simpa [hne_pos] using haeq

private theorem nsDelete_graphInv {n mCap base : ℕ}
    {s : DynamicMatchingHandleState n mCap} {x z₁ z₅ : Data rNS}
    {adjL fl₅ : Fin n → List (Fin (2 * mCap))} (eid lastEid : Fin mCap) (e : UndirectedEdge n)
    (pos : ℕ) (hG : NSGraphInv n mCap base s.handles (fun u => (s.mate u).isNone) x)
    (heid_some : s.handles eid = some e)
    (hpos_lt : pos < x.regs nsMCur) (hpos_eq : nsPosOf n mCap base x eid = pos)
    (hact_pos : nsActOf n base x pos = eid.val)
    (hlast_eq : nsActOf n base x (x.regs nsMCur - 1) = lastEid.val)
    (hlast_some : (s.handles lastEid).isSome = true)
    (hlast_pos : nsPosOf n mCap base x lastEid = x.regs nsMCur - 1)
    (hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1)
    (hm1_o : ∀ a, a < base + n ∨ (base + 2 * n ≤ a ∧ a < base + 5 * n) ∨
      base + 5 * n + 2 * mCap ≤ a → z₁.mem a = x.mem a)
    (hm5_to_1 : ∀ a, a < base + 2 * n ∨ (base + 4 * n ≤ a ∧ a < base + 5 * n + 4 * mCap) ∨
      base + 5 * n + 12 * mCap ≤ a → z₅.mem a = z₁.mem a)
    (hact1 : ∀ i < x.regs nsMCur - 1, nsActOf n base z₁ i =
      if i = pos then lastEid.val else nsActOf n base x i)
    (hpos1 : ∀ i : Fin mCap, nsPosOf n mCap base z₁ i =
      if i = lastEid then pos else nsPosOf n mCap base x i)
    (hDeg : ∀ v, nsDegOf n base x v = (adjL v).length)
    (hh0_in : ⟨2 * eid.val, by have := eid.isLt; omega⟩ ∈ adjL e.lo)
    (hh1_in : ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩ ∈ adjL e.hi)
    (hdeg_z5 : ∀ v, nsDegOf n base z₅ v =
      nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0)
    (hdll_a5 : DLLInv n (2 * mCap) (nsAdjHeadOf n base z₅) (nsAdjPrevOf n mCap base z₅)
      (nsAdjNextOf n mCap base z₅) (nsAdjOwner (Function.update s.handles eid none))
      (Function.update (Function.update adjL e.lo ((adjL e.lo).erase
        ⟨2 * eid.val, by have := eid.isLt; omega⟩)) e.hi ((adjL e.hi).erase
        ⟨2 * eid.val + 1, by have := eid.isLt; omega⟩)))
    (hdll_f5 : DLLInv n (2 * mCap) (nsFreeHeadOf n base z₅) (nsFreePrevOf n mCap base z₅)
      (nsFreeNextOf n mCap base z₅)
      (nsFreeOwner (Function.update s.handles eid none) (fun u => (s.mate u).isNone)) fl₅) :
    NSGraphInv n mCap base (Function.update s.handles eid none)
      (fun u => (s.mate u).isNone) z₅ := by
  let handles' := Function.update s.handles eid none
  have hmc_le := nsGraphInv_mCur_le hG
  have hact_z5 (i : ℕ) (hi : i < x.regs nsMCur - 1) :
      nsActOf n base z₅ i = if i = pos then lastEid.val else nsActOf n base x i :=
    (hm5_to_1 _ (Or.inr (Or.inl (by omega)))).trans (hact1 i hi)
  have hpos_z5 (i : Fin mCap) :
      nsPosOf n mCap base z₅ i = if i = lastEid then pos else nsPosOf n mCap base x i :=
    (hm5_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans (hpos1 i)
  have hcard' : (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome).card =
      x.regs nsMCur - 1 := by
    have hfilt : (Finset.univ.filter fun i : Fin mCap => (s.handles i).isSome) =
        insert eid (Finset.univ.filter fun i : Fin mCap => (handles' i).isSome) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases h : i = eid
      · subst h
        simp [heid_some]
      · simp [handles', h]
    have hm := hG.mCur_eq
    rw [hfilt, Finset.card_insert_of_notMem (by simp [handles'])] at hm
    omega
  have hact_lt5 : ∀ i < z₅.regs nsMCur, nsActOf n base z₅ i < mCap := fun i hi => by
    rw [hmc5] at hi
    rw [hact_z5 i hi]
    split_ifs
    · exact lastEid.isLt
    · exact hG.act_lt i (by omega)
  obtain ⟨hact_m5, hpos_m5⟩ := nsDelete_act_pos_inv eid lastEid e pos hG heid_some hpos_lt hpos_eq
    hact_pos hlast_eq hlast_some hlast_pos hmc5 hact_z5 hpos_z5 hact_lt5
  refine ⟨fun i j e' hi hj =>
      s.handles_inj i j e' (nsDelete_handles_sub heid_some hi).left
        (nsDelete_handles_sub heid_some hj).left,
    hmc5.trans hcard'.symm, hact_lt5, hact_m5, hpos_m5, fun i e' he' => ?_,
    fun u => (hm5_to_1 _ (Or.inr (Or.inl (by have := u.isLt; omega)))).trans
      ((hm1_o _ (Or.inr (Or.inl (by have := u.isLt; omega)))).trans (hG.vfree_eq u)),
    ⟨_, hdll_a5, fun v => by
      rw [hdeg_z5 v, hDeg v]
      by_cases h1' : v = e.hi
      · subst h1'
        simp only [or_true, ↓reduceIte, Function.update_self, List.length_erase_of_mem hh1_in]
      · by_cases h2' : v = e.lo
        · subst h2'
          simp only [true_or, ↓reduceIte, Function.update_of_ne h1', Function.update_self,
            List.length_erase_of_mem hh0_in]
        · simp [h1', h2']⟩,
    ⟨fl₅, hdll_f5⟩⟩
  have hie : i ≠ eid := fun h => by
    subst h
    simp at he'
  simp only [Function.update_of_ne hie] at he'
  obtain ⟨h0e, h1e⟩ := hG.heTo_eq i e' he'
  exact ⟨(hm5_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans
      ((hm1_o _ (Or.inr (Or.inr (by omega)))).trans h0e),
    (hm5_to_1 _ (Or.inr (Or.inl (by have := i.isLt; omega)))).trans
      ((hm1_o _ (Or.inr (Or.inr (by omega)))).trans h1e)⟩

private theorem nsDeleteEdgeCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (eid : Fin mCap)
    (hinv : NSInv n mCap w base s x) (hval : dynamicMatchingValid s (.deleteEdge eid))
    (ha0 : x.regs nsArg0 = eid.val) : ∃ y s' t, ExecWithin w nsDeleteEdgeCode x y t ∧
    s'.handles = Function.update s.handles eid none ∧ NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    t + 4 + neimanSolomonPotential y ≤
    neimanSolomonCharge s (.deleteEdge eid) + neimanSolomonPotential x := by
  obtain ⟨hb, hbr, hdel, hle1, hle2, hG, hM, hdeg_free⟩ := hinv
  have hval_isSome : (s.handles eid).isSome = true := hval
  cases heid_some : s.handles eid with
  | none =>
    rw [heid_some] at hval_isSome
    simp at hval_isSome
  | some e =>
    have ⟨heid_lt, hlo_lt, hhi_lt⟩ : _ ∧ _ ∧ _ := ⟨eid.isLt, e.lo.isLt, e.hi.isLt⟩
    have hmc_eq_card : x.regs nsMCur = s.edgeSet.card := nsEdgeSet_card_eq_mCur hG
    have hmc_le : x.regs nsMCur ≤ mCap := nsGraphInv_mCur_le hG
    let pos := nsPosOf n mCap base x eid
    obtain ⟨hpos_lt, hact_pos⟩ := hG.pos_mem eid (by rw [heid_some]; rfl)
    have hmc_pos : 0 < x.regs nsMCur := by omega
    let lastEid : Fin mCap := ⟨nsActOf n base x (x.regs nsMCur - 1), hG.act_lt _ (by omega)⟩
    obtain ⟨hlast_some, hlast_pos⟩ := hG.act_mem (x.regs nsMCur - 1) (by omega)
    let h0 : Fin (2 * mCap) := ⟨2 * eid.val, by omega⟩
    let h1 : Fin (2 * mCap) := ⟨2 * eid.val + 1, by omega⟩
    obtain ⟨adjL, hAdjDll, hDeg⟩ := hG.adj_dll
    obtain ⟨freeL, hFreeDll⟩ := hG.free_dll
    obtain ⟨hto0, hto1⟩ := hG.heTo_eq eid e heid_some
    have hown_a0 : nsAdjOwner s.handles h0 = some e.lo := by simp [nsAdjOwner, h0, heid_some]
    have hown_a1 : nsAdjOwner s.handles h1 = some e.hi := by
      have hd : (⟨(2 * eid.val + 1) / 2, by omega⟩ : Fin mCap) = eid := Fin.ext (by
        dsimp
        omega)
      simp [nsAdjOwner, h1, hd, heid_some]
    have hh0_in : h0 ∈ adjL e.lo := (hAdjDll.mem_iff e.lo h0).mpr hown_a0
    have hh1_in : h1 ∈ adjL e.hi := (hAdjDll.mem_iff e.hi h1).mpr hown_a1
    obtain ⟨z₁, h1_ex, hb1, hr1, hmc1, ha1_1, ha2_1, ht0_1, ht1_1, ht3_1, ht4_1, hdeg1, hact1,
      hpos1, hm1_o, hmod1⟩ :=
      nsDeletePreCode_exec hSpace hVal eid e pos lastEid hb hbr ha0 hmc_pos hmc_le hpos_lt rfl rfl
        hto0 hto1 (hDeg e.lo ▸ List.length_pos_of_mem hh0_in)
        (hDeg e.hi ▸ List.length_pos_of_mem hh1_in)
    have hbr1 : NSBaseRegs n mCap base z₁ :=
      nsBaseRegs_of_eq hbr (fun i hi => hr1 i (by omega) (nsReg_ne hi (by decide)))
    obtain ⟨z₂, z₂', z₃, z₄, z₅, fl₅, h2_ex, h2'_ex, h3_ex, h4_ex, h5_ex, hb5, hbr5, hr51,
      hm5_to_1, hmod_15, hdll_a5, hdll_f5⟩ :=
      nsEdgeDllPair_exec false hSpace hVal eid e heid_some hb1 hbr1 ha1_1 ha2_1 ht0_1 ht1_1 ht3_1
        ht4_1 (fun a ha => hm1_o a (by rcases ha with ⟨_, _⟩ | _ <;> omega)) hG hAdjDll hFreeDll
    have hreg5 (i : Fin rNS) (hi : i.val ≤ 25) (hne : i ≠ nsMCur) : z₅.regs i = x.regs i :=
      (hr51 i (by omega)).trans (hr1 i hi hne)
    have hmc5 : z₅.regs nsMCur = x.regs nsMCur - 1 := (hr51 nsMCur (by decide)).trans hmc1
    have hme5 : z₅.regs nsMEpoch = x.regs nsMEpoch := hreg5 nsMEpoch (by decide) (by decide)
    have hdl5_x : z₅.regs nsDelta = x.regs nsDelta := hreg5 nsDelta (by decide) (by decide)
    have hdeg_z5 (v : Fin n) : nsDegOf n base z₅ v =
        nsDegOf n base x v - if v = e.lo ∨ v = e.hi then 1 else 0 :=
      (hm5_to_1 _ (Or.inl (by have := v.isLt; omega))).trans (hdeg1 v)
    have hG5 := nsDelete_graphInv eid lastEid e pos hG heid_some hpos_lt rfl hact_pos rfl
      hlast_some hlast_pos hmc5 hm1_o hm5_to_1 hact1 hpos1 hDeg hh0_in hh1_in hdeg_z5
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdll_a5)
      (by simpa only [Bool.false_eq_true, ↓reduceIte] using hdll_f5)
    have hdel5 : z₅.regs nsDelta = Nat.sqrt (2 * z₅.regs nsMEpoch) + 1 := by
      rw [hdl5_x, hme5]
      exact hdel
    obtain ⟨y, s', t_p, hp_ex, hs'h, hs'inv, hmod_p, hpot_p⟩ :=
      nsDeletePostCode_exec hSpace hVal heid_some hb5 hbr5 hdel5 (by omega) (by omega) hG5
        (fun u => (hm5_to_1 _ (Or.inl (by have := u.isLt; omega))).trans
          ((hm1_o _ (Or.inl (by have := u.isLt; omega))).trans (hM.mate_eq u)))
        ((congrArg (2 * ·) (hreg5 nsMatchCnt (by decide) (by decide))).trans hM.matchCnt_eq)
        ((hr51 nsArg1 (by decide)).trans ha1_1) ((hr51 nsArg2 (by decide)).trans ha2_1)
        (fun f hf => by
          rw [hdeg_z5 f, hdl5_x]
          have := hdeg_free f hf
          omega)
    have hpot_x5 : neimanSolomonPotential z₅ ≤ neimanSolomonPotential x + nsPotConst := by
      simp only [neimanSolomonPotential, hmc5, hme5]
      unfold nsPotConst
      split_ifs <;> omega
    have hdel5_bound : z₅.regs nsDelta ≤ 2 * Nat.sqrt (2 * s.edgeSet.card + 2) + 3 := by
      rw [hdel5]
      have hbd := nsDelta_le_sqrt_bound (mEpoch := z₅.regs nsMEpoch) (mCard := s.edgeSet.card + 1)
        (by omega)
      simpa [Nat.mul_add] using hbd
    have hall_ex : ExecWithin w nsDeleteEdgeCode x y (25 + (15 + (2 + (15 + (22 + (22 + t_p)))))) :=
      h1_ex.seq (h2_ex.seq (by
        simpa [appendCode] using
          execWithin_append h2'_ex (h3_ex.seq (h4_ex.seq (h5_ex.seq hp_ex)))))
    refine ⟨y, s', _, hall_ex, hs'h, hs'inv,
      esModifies_trans hmod1 (esModifies_trans hmod_15 hmod_p), ?_⟩
    unfold nsPotConst at hpot_x5
    dsimp only [neimanSolomonCharge]
    omega
private theorem nsDispatchCode_exec {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap)) (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (o : DynamicMatchingOp n mCap)
    (hinv : NSInv n mCap w base s x) (hval : (dynamicMatchingSpec n mCap).valid s o)
    (harg : neimanSolomonArgMatch o x.regs) : ∃ y s' a m, Exec w nsDispatchCode x y m ∧
    (dynamicMatchingSpec n mCap).step s o s' a ∧ neimanSolomonDecode o y.regs = some a ∧
    NSInv n mCap w base s' y ∧
    Modifies (Block.mk base (neimanSolomonSpace n mCap)).footprint x.mem y.mem ∧
    m + neimanSolomonPotential y ≤ neimanSolomonCharge s o + neimanSolomonPotential x := by
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hinv.right.left.regs_zeroP]
  cases o with
  | matchingSize =>
    obtain ⟨ht1, ht0⟩ := harg
    obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := nsMatchingSizeCode_exec hinv
    refine ⟨y, s, (Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2, 1 + 1 + 1,
      Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
      ⟨rfl, rfl⟩, by simp [neimanSolomonDecode, hout]; rfl, hinv_y, hm ▸ Modifies.refl _ _,
      by simp [neimanSolomonCharge, hpot]⟩
  | matchedMate u =>
    obtain ⟨ht1, ht0, h0⟩ := harg
    obtain ⟨y, he, hm, hdec, hinv_y, hpot⟩ := nsMatchedMateCode_exec u hinv h0
    refine ⟨y, s, s.mate u, 2 + 2 + 1,
      Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
      ⟨rfl, rfl⟩, hdec, hinv_y, hm ▸ Modifies.refl _ _, by simp [neimanSolomonCharge, hpot]⟩
  | insertEdge eid e =>
    obtain ⟨ht1, ht0, h0, h1, h2⟩ := harg
    obtain ⟨y, s', t, ⟨m, hm, he⟩, hs'h, hinv_y, hmod, hpot⟩ :=
      nsInsertEdgeCode_exec hSpace hVal eid e hinv hval h0 h1 h2
    refine ⟨y, s', (), m + 1 + 2,
      Exec.branch_neg (mt (hcond nsTag1).mp ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
      ⟨hs'h, rfl⟩, rfl, hinv_y, hmod, by omega⟩
  | deleteEdge eid =>
    obtain ⟨ht1, ht0, h0⟩ := harg; obtain ⟨y, s', t, ⟨m, hm, he⟩, hs'h, hinv_y, hmod, hpot⟩ :=
      nsDeleteEdgeCode_exec hSpace hVal eid hinv hval h0
    refine ⟨y, s', (), m + 2 + 2,
      Exec.branch_neg (mt (hcond nsTag1).mp ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
      ⟨hs'h, rfl⟩, rfl, hinv_y, hmod, by omega⟩

/-- **Headline 2A (`NeimanSolomon` WordRAM Amortized Certificate + Worst-Case `O(1)` Queries):**
For any `n`, `mCap`, `base`, and word width `w` admitting the arena footprint
(`neimanSolomonSpace n mCap = 5 * n + 12 * mCap`) and value envelope, `neimanSolomonSubroutine`
realizes the relational `(3/2)`-approximate matching specification `dynamicMatchingSpec n mCap`
over `Basis.exact` (lifting to `Basis.standard` via `.toStandard`) with `0` initial potential,
`O(√(|E| + 1))` amortized WordRAM instruction charge per `insertEdge`/`deleteEdge` (strictly
independent of `n` in the sparse regime), and **worst-case `O(1)`** read-only queries (`≤ 10`
instructions for `matchedMate`, `≤ 8` instructions for `matchingSize`). -/
def neimanSolomonImpl {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32)) :
    WordRAM.StateTransitionImpl neimanSolomonSubroutine (dynamicMatchingSpec n mCap) w base
      ![n, mCap] (DynamicMatchingHandleState.empty n mCap) where
  space := neimanSolomonSpace n mCap
  spanTime := 18
  setupTime := 20
  initPotential := 0
  charge := neimanSolomonCharge
  rep := NSInv n mCap w base
  potential := neimanSolomonPotential
  encode := neimanSolomonEncode
  argMatch := neimanSolomonArgMatch
  decode := neimanSolomonDecode
  bounded := fun h => h.left
  arguments_fit := fun o _ i _ => nsArguments_fit hVal o i
  encode_matches := nsEncode_matches
  rep_supported := fun hreg hmem hb' h => nsInv_supported hreg hmem hb' h
  potential_supported := fun hreg _ _ => neimanSolomonPotential_supported hreg
  clear_nodup := by decide
  params_not_clear := fun j => by fin_cases j <;> decide
  incCur_eval := nsIncCur_eval
  span_exec := fun _ => nsAllocSpan_exec hSpace
  setup_exec := nsInitSetup_exec hSpace hVal
  step_exec := nsDispatchCode_exec hSpace hVal

section NeimanSolomonInterface
variable {n mCap w base : ℕ}
  (hSpace : Fits w (base + neimanSolomonSpace n mCap))
  (hVal : Fits w (4 * n + 4 * mCap + 32))

/-- Space footprint of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_space :
    (neimanSolomonImpl hSpace hVal).space = neimanSolomonSpace n mCap := by rfl
/-- Span-allocation instruction bound (`18`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_spanTime :
    (neimanSolomonImpl hSpace hVal).spanTime = 18 := by rfl
/-- Setup instruction bound (`20`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_setupTime :
    (neimanSolomonImpl hSpace hVal).setupTime = 20 := by rfl
/-- Fresh-initialization instruction bound (`38`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_initTime :
    (neimanSolomonImpl hSpace hVal).initTime = 38 := by rfl
/-- Amortized per-operation charge of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_charge :
    (neimanSolomonImpl hSpace hVal).charge = neimanSolomonCharge := by rfl
/-- Initial potential (`0`) of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_initPotential :
    (neimanSolomonImpl hSpace hVal).initPotential = 0 := by rfl
/-- Standalone argument encoder of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_encode :
    (neimanSolomonImpl hSpace hVal).encode = neimanSolomonEncode := by rfl
/-- Inline argument-matching predicate of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_argMatch :
    (neimanSolomonImpl hSpace hVal).argMatch = neimanSolomonArgMatch := by rfl
/-- Output register decoder of `neimanSolomonImpl`. -/
@[simp] theorem neimanSolomonImpl_decode :
    (neimanSolomonImpl hSpace hVal).decode = neimanSolomonDecode := by rfl
/-- Canonical native `ResultType` layout for `DynamicMatchingOp`. -/
@[expose] def neimanSolomonResultType {n mCap : ℕ} : DynamicMatchingOp n mCap → ResultType
  | .insertEdge _ _ | .deleteEdge _ => .unit
  | .matchedMate _ => .option (.fin n)
  | .matchingSize => .nat
private def nsNativeResultCode : Code .exact rNS := ram_exact[
  if nsTag1 = nsZeroP then [ if nsTag0 = nsZeroP then [ nsT0 ← nsZeroP ]
    else [ if nsOut = nsZeroP then [ nsT0 ← nsZeroP ]
      else [ nsT0 ← nsOut - nsOneP; nsOut ← nsOneP ] ] ] else [ nsT0 ← nsZeroP ] ]
private def nsNativeResultReady {n mCap : ℕ} : DynamicMatchingOp n mCap → Data rNS → Prop
  | .matchingSize, x => x.regs nsTag1 = 0 ∧ x.regs nsTag0 = 0
  | .matchedMate _, x => x.regs nsTag1 = 0 ∧ x.regs nsTag0 ≠ 0
  | .insertEdge _ _, x => x.regs nsTag1 ≠ 0 ∧ x.regs nsTag0 = 0
  | .deleteEdge _, x => x.regs nsTag1 ≠ 0 ∧ x.regs nsTag0 ≠ 0
private def nsResultRecodingExact :
    NativeResultRecoding (dynamicMatchingSpec n mCap).Result .exact rNS w
      (neimanSolomonImpl hSpace hVal).decode (neimanSolomonImpl hSpace hVal).rep
      (neimanSolomonImpl hSpace hVal).potential where
  code := nsNativeResultCode
  resultBank i := if i = 0 then nsOut else nsT0
  resultType := neimanSolomonResultType
  resultType_eq o := by cases o <;> rfl
  ready := nsNativeResultReady
  time := 7
  execute {s x} o a hrep hb hready hd := by
    have hzero := hrep.right.left.regs_zeroP; have hone := hrep.right.left.regs_oneP
    have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
      simp [Cond.Holds, hzero]
    have hpres_t0 (i : Fin rNS) (hi : nsInputReg i = false) : (x.set nsT0 0).regs i = x.regs i :=
      Data.set_regs_of_ne (fun h => by subst h; simp [nsInputReg] at hi) _
    have hcopy0 : Exec w (.op (B := .exact) (.copy nsT0 nsZeroP)) x (x.set nsT0 0) 1 :=
      Exec.op (by simp [Op.eval_copy, hzero])
    cases o with
    | matchingSize =>
      obtain ⟨ht1, ht0⟩ := hready
      have he : Exec w nsNativeResultCode x (x.set nsT0 0) 3 :=
        Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) hcopy0)
      change some (x.regs nsOut) = some a at hd; cases hd
      exact ⟨x.set nsT0 0, ⟨3, by omega, he⟩, by simp [neimanSolomonResultType]; rfl,
        nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
        neimanSolomonPotential_supported hpres_t0, rfl⟩
    | insertEdge _ _ | deleteEdge _ =>
      have he : Exec w nsNativeResultCode x (x.set nsT0 0) 3 :=
        Exec.branch_neg (mt (hcond nsTag1).mp hready.1) hcopy0
      exact ⟨x.set nsT0 0, ⟨3, by omega, he⟩, by cases a; rfl,
        nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
        neimanSolomonPotential_supported hpres_t0, rfl⟩
    | matchedMate u =>
      obtain ⟨ht1, ht0⟩ := hready
      change (if x.regs nsOut = 0 then some none
        else if h : x.regs nsOut - 1 < n then some (some ⟨x.regs nsOut - 1, h⟩) else none) =
        some a at hd
      by_cases hout : x.regs nsOut = 0
      · have he : Exec w nsNativeResultCode x (x.set nsT0 0) 5 :=
          Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0)
            (Exec.branch_pos ((hcond nsOut).mpr hout) hcopy0))
        simp only [hout, ↓reduceIte] at hd; cases hd
        exact ⟨x.set nsT0 0, ⟨5, by omega, he⟩, by
            simp [neimanSolomonResultType, ResultType.decode, hout]; rfl,
          nsInv_supported hpres_t0 (fun _ _ => rfl) (he.bounded hb) hrep,
          neimanSolomonPotential_supported hpres_t0, rfl⟩
      · simp only [hout, ↓reduceIte] at hd; split_ifs at hd with hlt; cases hd
        let y₁ := x.set nsT0 (x.regs nsOut - 1); let y₂ := y₁.set nsOut 1
        have hsub : Exec w (.op (.exactBin .sub nsT0 nsOut nsOneP)) x y₁ 1 :=
          Exec.op (by
            have hge : 1 ≤ x.regs nsOut := Nat.pos_of_ne_zero hout
            have hfit : Fits w (x.regs nsOut - 1) := (hb.left nsOut).of_le (Nat.sub_le _ _)
            simp [Op.eval_exactBin, BinOp.evalExact, Data.put, hone, hge, hfit, y₁])
        have hcp : Exec w (.op (B := .exact) (.copy nsOut nsOneP)) y₁ y₂ 1 :=
          Exec.op (by
            simp [Op.eval_copy, y₁, y₂, Data.set_regs_of_ne (by decide : nsOneP ≠ nsT0), hone])
        have he : Exec w nsNativeResultCode x y₂ 7 :=
          Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0)
            (Exec.branch_neg (mt (hcond nsOut).mp hout) (hsub.seq hcp)))
        have hpres : ∀ i : Fin rNS, nsInputReg i = false → y₂.regs i = x.regs i := fun i hi => by
          have h1 : i ≠ nsOut := fun h => by subst h; simp [nsInputReg] at hi
          have h2 : i ≠ nsT0 := fun h => by subst h; simp [nsInputReg] at hi
          simp [y₂, y₁, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2]
        exact ⟨y₂, ⟨7, by omega, he⟩, by
            simp [neimanSolomonResultType, ResultType.decode, y₂, y₁, hlt]; rfl,
          nsInv_supported hpres (fun _ _ => rfl) (he.bounded hb) hrep,
          neimanSolomonPotential_supported hpres, rfl⟩

/-- Paid 7-instruction canonical `NativeResultRecoding` for standalone `Basis.standard`
`neimanSolomonImpl` execution via `.toStandard.toAmortized` /
`.toStandard.run_client_demonic_amortized`. -/
def neimanSolomonResultRecoding :
    NativeResultRecoding (dynamicMatchingSpec n mCap).Result .standard rNS w
      (neimanSolomonImpl hSpace hVal).toStandard.decode
      (neimanSolomonImpl hSpace hVal).toStandard.rep
      (neimanSolomonImpl hSpace hVal).toStandard.potential :=
  (nsResultRecodingExact hSpace hVal).mapSimulates .exactStandard

/-- Instruction budget (`7`) of `neimanSolomonResultRecoding`. -/
@[simp] theorem neimanSolomonResultRecoding_time :
    (neimanSolomonResultRecoding hSpace hVal).time = 7 := by rfl

/-- `neimanSolomonSubroutine.toStandard.code` preserves the two opcode tag registers, discharging
the runtime readiness precondition of `neimanSolomonResultRecoding` for
`StateTransitionImpl.toAmortized` and `StateTransitionImpl.run_client_demonic_amortized`. -/
theorem neimanSolomonResultRecoding_ready {s x o y m}
    (_hr : (neimanSolomonImpl hSpace hVal).toStandard.rep s x)
    (_hv : (dynamicMatchingSpec n mCap).valid s o)
    (harg : (neimanSolomonImpl hSpace hVal).toStandard.argMatch o x.regs)
    (he : Exec w neimanSolomonSubroutine.toStandard.code x y m) :
    (neimanSolomonResultRecoding hSpace hVal).ready o y := by
  have ht1 : y.regs nsTag1 = x.regs nsTag1 := he.regs_eq (by decide)
  have ht0 : y.regs nsTag0 = x.regs nsTag0 := he.regs_eq (by decide)
  change neimanSolomonArgMatch o x.regs at harg; change nsNativeResultReady o y
  cases o <;> simp_all [neimanSolomonArgMatch, nsNativeResultReady]

end NeimanSolomonInterface

/-- **Headline 2A-Mate (Worst-Case `O(1)` Read-Only `matchedMate` Certificate):**
Every `matchedMate u` call on `neimanSolomonImpl` executes in **exact `5 ≤ 10` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `s.mate u`. -/
theorem neimanSolomon_matchedMate_worstCase {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS} (u : Fin n)
    (hRep : (neimanSolomonImpl hSpace hVal).rep s x)
    (hArg : (neimanSolomonImpl hSpace hVal).argMatch (.matchedMate u) x.regs) :
    ∃ y k, Exec w neimanSolomonSubroutine.code x y k ∧ k ≤ 10 ∧ y.mem = x.mem ∧
      (neimanSolomonImpl hSpace hVal).rep s y ∧
      (neimanSolomonImpl hSpace hVal).potential y = (neimanSolomonImpl hSpace hVal).potential x ∧
      (neimanSolomonImpl hSpace hVal).decode (.matchedMate u) y.regs = some (s.mate u) := by
  change NSInv n mCap w base s x at hRep
  change neimanSolomonArgMatch (mCap := mCap) (.matchedMate u) x.regs at hArg
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.right.left.regs_zeroP]
  obtain ⟨ht1, ht0, h0⟩ := hArg
  obtain ⟨y, he, hm, hdec, hinv_y, hpot⟩ := nsMatchedMateCode_exec u hRep h0; exact ⟨y, 5,
    Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_neg (mt (hcond nsTag0).mp ht0) he),
    by omega, hm, hinv_y, hpot, hdec⟩

/-- **Headline 2A-Size (Worst-Case `O(1)` Read-Only `matchingSize` Certificate):**
Every `matchingSize` call on `neimanSolomonImpl` executes in **exact `3 ≤ 8` WordRAM
instructions** without modifying memory (`y.mem = x.mem`) or changing potential, preserving
`rep s y` and returning `M.card`. -/
theorem neimanSolomon_matchingSize_worstCase {n mCap w base : ℕ}
    (hSpace : Fits w (base + neimanSolomonSpace n mCap))
    (hVal : Fits w (4 * n + 4 * mCap + 32))
    {s : DynamicMatchingHandleState n mCap} {x : Data rNS}
    (hRep : (neimanSolomonImpl hSpace hVal).rep s x)
    (hArg : (neimanSolomonImpl hSpace hVal).argMatch .matchingSize x.regs) :
    ∃ y k, Exec w neimanSolomonSubroutine.code x y k ∧ k ≤ 8 ∧ y.mem = x.mem ∧
      (neimanSolomonImpl hSpace hVal).rep s y ∧
      (neimanSolomonImpl hSpace hVal).potential y = (neimanSolomonImpl hSpace hVal).potential x ∧
      (neimanSolomonImpl hSpace hVal).decode .matchingSize y.regs =
        some ((Finset.univ.filter fun u : Fin n => (s.mate u).isSome).card / 2) := by
  change NSInv n mCap w base s x at hRep
  change neimanSolomonArgMatch (n := n) (mCap := mCap) .matchingSize x.regs at hArg
  have hcond (r : Fin rNS) : (Cond.eq r nsZeroP).Holds x ↔ x.regs r = 0 := by
    simp [Cond.Holds, hRep.right.left.regs_zeroP]
  obtain ⟨ht1, ht0⟩ := hArg; obtain ⟨y, he, hm, hout, hinv_y, hpot⟩ := nsMatchingSizeCode_exec hRep
  exact ⟨y, 3,
    Exec.branch_pos ((hcond nsTag1).mpr ht1) (Exec.branch_pos ((hcond nsTag0).mpr ht0) he),
    by omega, hm, hinv_y, hpot, by
      change neimanSolomonDecode (mCap := mCap) .matchingSize y.regs = _
      simp [neimanSolomonDecode, hout]⟩

end Cslib.DataStructure.DynamicGraph
