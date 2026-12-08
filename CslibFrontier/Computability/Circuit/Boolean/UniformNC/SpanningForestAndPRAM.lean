/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Algorithms.Lean.Scheduling.Precedence
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Algorithms.Lean.Scheduling.Brent
import CslibFrontier.Computability.Circuit.Boolean.DepthTime
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.MatrixSquaring
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.HaltsAt
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size

/-!
# Deterministic Logspace / `L`-Uniform `NC²` MSF & `CREW`-to-`WordRAM`/`NC` Simulation

Deterministic parallel (`FL` / `L` / `LogspaceUniformNC 2`) minimum spanning forest search and
decision on arbitrary weighted multigraphs, together with write-conflict-free synchronous `CREW`
work-span scheduling ([Brent1974], Lemma 2), deterministic two-pass per-schedule lowering onto
`Cslib.WordRAM.Code Basis.standard`, `O(log n)`-round parallel pointer-jumping, and `L`-uniform
static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC` circuit compilation.

## Scope and honesty notes

* **Minimum spanning forest (`FL`, `L`, `LogspaceUniformNC 2`)**: proved unconditionally on
  canonical `MultiTapeTM` (`ComputableInLogSpace`, `L`) and fan-in-2 De Morgan circuits
  (`LogspaceUniformNC 2`) for arbitrary binary-encoded weighted multigraphs (allowing parallel
  edges, self-loops, disconnected components, duplicate weights, and arbitrarily large binary
  vertex/weight encodings), via quadratic tie-breaking `(m * m + 1) * w + idx` and Reingold's
  `USTCON_mem_L` [Reingold2008] composed with `L_subset_NL` and
  `mem_LogspaceUniformNC_two_of_recognizesInSpace` [Borodin1977].
* **Static-write `CREW` schedules to `WordRAM` and Brent scheduling**: each synchronous
  `CREWStage P M` carries static (data-independent) activation flags `active`, target addresses
  `writeAddr`, and executable `CREWOp M` instructions (constants, copies, `Basis.standard` binary
  operations, one-level indirect pointer-jumping `mem[mem[ptr]]`, and conditional selection) plus
  pairwise write-conflict freedom (`disjoint_writes`), without indirect or runtime-conditional
  writes. Word-width non-overflow (`CREWScheduleFits`) is required only on the reachable memory
  states `crewRunMemPrefix sched initMem.mem t` along the run, so overflowing-in-general binary
  operations (`.add`, `.mul`, `.shiftLeft`) are genuinely inhabitable whenever reachable operands
  stay within `w` bits. `execWithin_compileCREWToWordRAM` unrolls any `T`-stage schedule of active
  work `W` (statically eliding inactive processors) into a straight-line `rand`-free
  `Code Basis.standard 12` AST of length `Θ(W + T)` running in at most `14 * W + 2 * T + 1`
  instructions (`ExecWithin`), using `[M, M + P)` as a Pass 1 scratch buffer while preserving
  `[0, M)` — an original per-schedule non-uniform lowering rather than an `O(1)`-code-size uniform
  `WordRAM` interpreter.
* **Static-addressing 1-bit Boolean `CREW` to `LogspaceUniformNC (k + 1)`**:
  `mem_LUniformNC_succ_of_uniformBoolCREWFamily` formalizes the write-resolution OR-tree
  depth-expansion compilation step (after [StockmeyerVishkin1984] and [Vollmer1999], Chapter 4) on
  `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule families (all
  four cell addresses `condCell`, `writeCell`, `arg1`, `arg2` are fixed functions of `(n, t, p)`)
  with runtime conditional writes (`DisjointWrites`) and `O((log₂ n)^k)` stages, yielding
  `LogspaceUniformNC (k + 1)` circuits via
  `Cslib.Circuits.Boolean.MatrixSquaring.computableInLogSpace_encCircuit`. Full arbitrary-word-width
  indirect-addressing PRAM-to-`LogspaceUniformNC` compilation is not claimed by this theorem.

## Main definitions

* `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight`: quadratic index tie-breaking weight
  `(m * m + 1) * w + idx`.
* `Cslib.Circuits.Boolean.ParallelMSF.strictLighterGraph`: strictly lighter simple threshold
  subgraph excluding self-loops and edges of tie-broken weight at least edge `i`.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF`: cycle-property threshold MSF.
* `Cslib.Circuits.Boolean.ParallelMSF.RawWeightedEdge`,
  `Cslib.Circuits.Boolean.ParallelMSF.encRawWeightedEdge`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedEdgeList`,
  `Cslib.Circuits.Boolean.ParallelMSF.RawWeightedMultigraph`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedMultigraph`: raw weighted multigraph edges,
  multigraph records, and their `enc_structure` binary encodings.
* `Cslib.Circuits.Boolean.ParallelMSF.WeightedGraphEdgeQuery`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedGraphEdgeQuery`,
  `Cslib.Circuits.Boolean.ParallelMSF.WeightedGraphWeightBound`,
  `Cslib.Circuits.Boolean.ParallelMSF.encWeightedGraphWeightBound`: MSF decision instances and
  their `enc_structure` binary encodings.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFEdgeSelected`,
  `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask`,
  `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFWeight`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe`: canonical MSF indicator bit,
  mask, weight, and decision problems.
* `Cslib.Circuits.Boolean.ParallelMSF.CREWOp`,
  `Cslib.Circuits.Boolean.ParallelMSF.CREWStage`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewStageMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewRunMemPrefix`,
  `Cslib.Circuits.Boolean.ParallelMSF.CREWScheduleFits`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewRunMem`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewActiveWork`,
  `Cslib.Circuits.Boolean.ParallelMSF.ActiveTask`,
  `Cslib.Circuits.Boolean.ParallelMSF.crewPrec`,
  `Cslib.Circuits.Boolean.ParallelMSF.MemRepresents`,
  `Cslib.Circuits.Boolean.ParallelMSF.compileCREWToWordRAM`: synchronous write-conflict-free
  static-write `CREW` schedule model, reachable-state non-overflow predicate, work-span precedence
  DAG, and per-schedule two-pass `WordRAM` unroller.
* `Cslib.Circuits.Boolean.ParallelMSF.boruvkaPointerJumpStage`,
  `Cslib.Circuits.Boolean.ParallelMSF.pointerJumpSchedule`: parallel pointer-jumping `CREW`
  schedule.
* `Cslib.Circuits.Boolean.ParallelMSF.CREWIndex`,
  `Cslib.Circuits.Boolean.ParallelMSF.encCREWIndex`,
  `Cslib.Circuits.Boolean.ParallelMSF.UniformBoolCREWFamily`: `L`-uniform polynomial-processor
  static-addressing 1-bit Boolean `CREW` schedule index and family with runtime conditional writes.

## Main results

* `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight_injective_of_lt`,
  `Cslib.Circuits.Boolean.ParallelMSF.msfTieWeight_lt_iff_of_lt`,
  `Cslib.Circuits.Boolean.ParallelMSF.sum_le_of_sum_msfTieWeight_le`: injectivity, lexicographic
  order, and arbitrary-subset sum monotonicity of quadratic tie-breaking.
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalThresholdMSF_isMinSpanningForest`: cycle-property
  threshold characterization of the canonical tie-broken minimum spanning forest [Kruskal1956]
  [CLRS2009].
* `Cslib.Circuits.Boolean.ParallelMSF.canonicalMSFMask_map_weightedEdges`: exact agreement between
  `canonicalMSFMask` on raw multigraphs and `canonicalThresholdMSF` on `WeightedEdge n ℕ`.
* `Cslib.Circuits.Boolean.ParallelMSF.computableInLogSpace_canonicalMSFMask`: deterministic `FL`
  computation of the canonical MSF indicator mask [Reingold2008] [NisanTaShma1995].
* `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_mem_L`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_mem_L`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestEdgeMem_image_mem_LUniformNC_two`,
  `Cslib.Circuits.Boolean.ParallelMSF.MinSpanningForestWeightLe_image_mem_LUniformNC_two`:
  deterministic `L` and `LogspaceUniformNC 2` membership of MSF edge-membership and total-weight
  decision problems [Reingold2008] [Borodin1977].
* `Cslib.Circuits.Boolean.ParallelMSF.greedy_makespan_le_of_crewSchedule`,
  `Cslib.Circuits.Boolean.ParallelMSF.exists_brentSchedule_of_crewSchedule`: Brent work-span
  scheduling bounds on `CREW` active-task DAGs ([Brent1974], Lemma 2).
* `Cslib.Circuits.Boolean.ParallelMSF.execWithin_compileCREWToWordRAM`: per-schedule work-time
  `WordRAM` unrolling (`14 * W + 2 * T + 1` instructions, `rand`-free, `Θ(W + T)` code size) of
  any static-write synchronous `CREW` schedule under reachable-state non-overflow
  (`CREWScheduleFits`).
* `Cslib.Circuits.Boolean.ParallelMSF.crewRunMem_pointerJump_eq_iterate`,
  `Cslib.Circuits.Boolean.ParallelMSF.pointerJump_converges_in_log_rounds`: intermediate
  `2^R`-doubling and `O(log n)`-round rooted-forest flattening step by parallel pointer-jumping
  (after [ChongHanLam2001]; does not prove Chong–Han–Lam's `O(log n)`-time `EREW` PRAM MST
  algorithm, which remains open).
* `Cslib.Circuits.Boolean.ParallelMSF.mem_LUniformNC_succ_of_uniformBoolCREWFamily`:
  write-resolution OR-tree compilation of `O((log₂ n)^k)`-stage `L`-uniform static-addressing
  1-bit Boolean `CREW` schedules into `LogspaceUniformNC (k + 1)` (after [StockmeyerVishkin1984]
  and [Vollmer1999], Chapter 4).

## References

* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapters 23 and 27][CLRS2009]
* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [N. Nisan and A. Ta-Shma, *Symmetric logspace is closed under complement*][NisanTaShma1995]
* [A. Borodin, *On Relating Time and Space to Size and Depth*][Borodin1977]
* [R. P. Brent, *The parallel evaluation of general arithmetic expressions*][Brent1974]
* [K. W. Chong, Y. Han and T. W. Lam, *Concurrent threads and optimal parallel minimum spanning
  trees algorithm*][ChongHanLam2001]
* [L. Stockmeyer and U. Vishkin, *Simulation of Parallel Random Access Machines by
  Circuits*][StockmeyerVishkin1984]
* [H. Vollmer, *Introduction to Circuit Complexity*, Chapter 4][Vollmer1999]
-/

public section

namespace Cslib.Circuits.Boolean.ParallelMSF

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Scheduling.Precedence
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.WordRAM
open Cslib.DataStructure.DisjointSet
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Part 1: Quadratic Tie-Breaking and Cycle-Property Threshold MSF -/

/-- Quadratic index tie-breaking weight `(m * m + 1) * w + idx`: strictly injective across
`idx < m` and strictly monotone with respect to subset weight sums on all subsets of `Fin m`. -/
@[expose] def msfTieWeight (m w idx : ℕ) : ℕ :=
  (m * m + 1) * w + idx

/-- `msfTieWeight m` is jointly injective in `(w, idx)` for `idx < m`. -/
theorem msfTieWeight_injective_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (heq : msfTieWeight m w₁ i₁ = msfTieWeight m w₂ i₂) :
    w₁ = w₂ ∧ i₁ = i₂ := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  have h1 : i₁ < m * m + 1 := by omega
  have h2 : i₂ < m * m + 1 := by omega
  dsimp only [msfTieWeight] at heq
  have hw : w₁ = w₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m * m + 1) * (w₁ + 1) ≤ (m * m + 1) * w₂ := Nat.mul_le_mul_left _ hlt
      rw [Nat.mul_succ] at this
      omega
    · have : (m * m + 1) * (w₂ + 1) ≤ (m * m + 1) * w₁ := Nat.mul_le_mul_left _ hgt
      rw [Nat.mul_succ] at this
      omega
  exact ⟨hw, by subst hw; omega⟩

/-- For `i₁, i₂ < m`, `msfTieWeight m` orders pairs `(w, i)` lexicographically. -/
theorem msfTieWeight_lt_iff_of_lt {m w₁ w₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) :
    msfTieWeight m w₁ i₁ < msfTieWeight m w₂ i₂ ↔ w₁ < w₂ ∨ (w₁ = w₂ ∧ i₁ < i₂) := by
  have hm : m ≤ m * m := Nat.le_mul_self m
  dsimp only [msfTieWeight]
  constructor
  · intro hlt
    rcases lt_trichotomy w₁ w₂ with h | rfl | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (m * m + 1) * (w₂ + 1) ≤ (m * m + 1) * w₁ := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (m * m + 1) * (w₁ + 1) ≤ (m * m + 1) * w₂ := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this
      omega
    · omega

private theorem sum_fin_val_lt_sq_add_one {m : ℕ} (S : Finset (Fin m)) :
    ∑ i ∈ S, i.val < m * m + 1 := by
  have hle : ∑ i ∈ S, i.val ≤ ∑ _i ∈ S, m :=
    Finset.sum_le_sum fun i _ => i.isLt.le
  have hcard : S.card ≤ m := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ S
  rw [Finset.sum_const, smul_eq_mul] at hle
  have hmul : S.card * m ≤ m * m := Nat.mul_le_mul_right m hcard
  omega

/-- Subset-sum monotonicity of quadratic tie-breaking: comparing tie-broken sums on arbitrary
subsets of `Fin m` preserves the original weight sum order. -/
theorem sum_le_of_sum_msfTieWeight_le {m : ℕ} (w : Fin m → ℕ) {S₁ S₂ : Finset (Fin m)}
    (h : ∑ i ∈ S₁, msfTieWeight m (w i) i.val ≤ ∑ i ∈ S₂, msfTieWeight m (w i) i.val) :
    ∑ i ∈ S₁, w i ≤ ∑ i ∈ S₂, w i := by
  have h1 : ∑ i ∈ S₁, msfTieWeight m (w i) i.val =
      (m * m + 1) * (∑ i ∈ S₁, w i) + ∑ i ∈ S₁, i.val := by
    simp only [msfTieWeight, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ i ∈ S₂, msfTieWeight m (w i) i.val =
      (m * m + 1) * (∑ i ∈ S₂, w i) + ∑ i ∈ S₂, i.val := by
    simp only [msfTieWeight, Finset.sum_add_distrib, Finset.mul_sum]
  rw [h1, h2] at h
  have hlt2 := sum_fin_val_lt_sq_add_one S₂
  by_contra hgt
  push Not at hgt
  have hmul : (m * m + 1) * ((∑ i ∈ S₂, w i) + 1) ≤ (m * m + 1) * (∑ i ∈ S₁, w i) :=
    Nat.mul_le_mul_left _ hgt
  rw [Nat.mul_succ] at hmul
  omega

/-- Strictly lighter simple threshold subgraph `G_{< i}` on `Fin n` excluding self-loops and edges
whose quadratic tie-broken weight is at least that of edge `i`. -/
@[expose] def strictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ)) (i : Fin es.length) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b =>
    ∃ j : Fin es.length,
      (es[j.val]).u ≠ (es[j.val]).v ∧
      msfTieWeight es.length (es[j.val]).weight j.val <
        msfTieWeight es.length (es[i.val]).weight i.val ∧
      (((es[j.val]).u = a ∧ (es[j.val]).v = b) ∨
        ((es[j.val]).u = b ∧ (es[j.val]).v = a))

/-- Explicit edge list of all non-loop edges strictly lighter than edge `i` under `msfTieWeight`. -/
@[expose] def strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun j =>
    let e := es[j.val]
    if e.u ≠ e.v ∧
        msfTieWeight es.length e.weight j.val <
          msfTieWeight es.length (es[i.val]).weight i.val then
      some e
    else none

private theorem toSimpleGraph_strictLighterEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    toSimpleGraph (strictLighterEdges es i) = strictLighterGraph es i := by
  ext a b
  rw [toSimpleGraph_adj, strictLighterGraph, SimpleGraph.fromRel_adj]
  simp only [strictLighterEdges, List.mem_map, List.mem_filterMap, List.mem_finRange, true_and,
    WeightedEdge.sym2_eq]
  constructor
  · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
    split_ifs at hj with hcond
    · injection hj with he
      subst he
      refine ⟨hne, Or.inl ⟨j, hcond.1, hcond.2, ?_⟩⟩
      rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
  · rintro ⟨hne, ⟨j, hne_j, hlt_j, hpair⟩ | ⟨j, hne_j, hlt_j, hpair⟩⟩
    · refine ⟨⟨es[j.val], ⟨j, ?_⟩, ?_⟩, hne⟩
      · exact ite_eq_left ⟨hne_j, hlt_j⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    · refine ⟨⟨es[j.val], ⟨j, ?_⟩, ?_⟩, hne⟩
      · exact ite_eq_left ⟨hne_j, hlt_j⟩
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Sym2.eq_swap
        · rfl

/-- Computable decidability of reachability in `strictLighterGraph es i` via `edgePartition`. -/
instance instDecidableRelReachableStrictLighterGraph {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : DecidableRel (strictLighterGraph es i).Reachable := fun a b =>
  decidable_of_iff ((edgePartition (strictLighterEdges es i)).rel a b = true)
    (by rw [rel_edgePartition_iff_reachable, toSimpleGraph_strictLighterEdges])

/-- Cycle-property threshold selection of edges of `es`: retain edge `i` iff it is not a self-loop
and its endpoints are disconnected in `strictLighterGraph es i`. -/
@[expose] def canonicalThresholdMSF {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    List (WeightedEdge n ℕ) :=
  (List.finRange es.length).filterMap fun i =>
    let e := es[i.val]
    if e.u ≠ e.v ∧ ¬ (strictLighterGraph es i).Reachable e.u e.v then some e else none

private def tieBrokenEdge {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) : WeightedEdge n ℕ :=
  ⟨(es[i.val]).u, (es[i.val]).v, msfTieWeight es.length (es[i.val]).weight i.val⟩

private def tieBrokenEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List (WeightedEdge n ℕ) :=
  (List.finRange es.length).map (tieBrokenEdge es)

private theorem nodup_weights_tieBrokenEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    ((tieBrokenEdges es).map WeightedEdge.weight).Nodup := by
  rw [tieBrokenEdges, List.map_map]
  refine (List.nodup_finRange es.length).map fun i j hij => ?_
  have ⟨_, hidx⟩ := msfTieWeight_injective_of_lt i.isLt j.isLt hij
  exact Fin.ext hidx

private theorem kruskalScan_append {n : ℕ} {W : Type} (p : Partition n)
    (l₁ l₂ : List (WeightedEdge n W)) :
    kruskalScan p (l₁ ++ l₂) = kruskalScan p l₁ ++ kruskalScan (edgePartitionFrom p l₁) l₂ := by
  induction l₁ generalizing p with
  | nil => rfl
  | cons e l₁ ih =>
    rw [List.cons_append, kruskalScan_cons, kruskalScan_cons, edgePartitionFrom_cons]
    cases hrel : p.rel e.u e.v
    · simp only [Bool.not_false, ↓reduceIte, List.cons_append]
      exact congrArg (e :: ·) (ih (p.merge e.u e.v))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Partition.merge_of_rel hrel]
      exact ih p

private theorem mem_kruskalScan_iff_of_sorted_nodup {n : ℕ} {sorted : List (WeightedEdge n ℕ)}
    (hsorted : sorted.Pairwise (fun a b => a.weight ≤ b.weight))
    (hnodup : (sorted.map WeightedEdge.weight).Nodup)
    {e : WeightedEdge n ℕ} (he : e ∈ sorted) :
    e ∈ kruskalScan (Partition.discrete n) sorted ↔
      (edgePartition (sorted.filter fun f =>
        decide (f.weight < e.weight))).rel e.u e.v = false := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
  rw [List.pairwise_append] at hsorted
  obtain ⟨hl₁_s, hl₂_s, hcross⟩ := hsorted
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnodup
  obtain ⟨_, ⟨he_not_l₂, _⟩, hdisj⟩ := hnodup
  have hl₁_lt : ∀ f ∈ l₁, f.weight < e.weight := fun f hf => by
    have hle := hcross f hf e List.mem_cons_self
    have hne : f.weight ≠ e.weight := fun h => by
      have hm1 : f.weight ∈ l₁.map WeightedEdge.weight := List.mem_map_of_mem hf
      have hm2 : e.weight ∈ e.weight :: l₂.map WeightedEdge.weight := List.mem_cons_self
      exact hdisj f.weight hm1 e.weight hm2 h
    omega
  have hl₂_gt : ∀ f ∈ l₂, e.weight < f.weight := fun f hf => by
    have hle := (List.pairwise_cons.mp hl₂_s).1 f hf
    have hne : e.weight ≠ f.weight := fun h => he_not_l₂ (h ▸ List.mem_map_of_mem hf)
    omega
  have hfilt : (l₁ ++ e :: l₂).filter (fun f => decide (f.weight < e.weight)) = l₁ := by
    rw [List.filter_append, List.filter_cons]
    have h1 : l₁.filter (fun f => decide (f.weight < e.weight)) = l₁ :=
      List.filter_eq_self.mpr fun f hf => decide_eq_true (hl₁_lt f hf)
    have h2 : l₂.filter (fun f => decide (f.weight < e.weight)) = [] :=
      List.filter_eq_nil_iff.mpr fun f hf => by
        simp only [decide_eq_true_eq]
        exact Nat.not_lt.mpr (hl₂_gt f hf).le
    simp only [h1, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, h2, List.append_nil]
  rw [hfilt, kruskalScan_append, kruskalScan_cons]
  have hnot_l₁ : e ∉ kruskalScan (Partition.discrete n) l₁ := fun hmem =>
    Nat.lt_irrefl e.weight (hl₁_lt e ((kruskalScan_sublist _ _).subset hmem))
  have hnot_l₂ : ∀ p, e ∉ kruskalScan p l₂ := fun p hmem =>
    Nat.lt_irrefl e.weight (hl₂_gt e ((kruskalScan_sublist _ _).subset hmem))
  change e ∈ kruskalScan (Partition.discrete n) l₁ ++
      (if !(edgePartition l₁).rel e.u e.v then
        e :: kruskalScan ((edgePartition l₁).merge e.u e.v) l₂
      else kruskalScan (edgePartition l₁) l₂) ↔ _
  cases hrel : (edgePartition l₁).rel e.u e.v
  · simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_cons, true_or, or_true]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append, hnot_l₁,
      hnot_l₂, or_self, Bool.true_eq_false]

private theorem edgePartitionFrom_map_weight {n : ℕ} {W₁ W₂ : Type}
    (f : WeightedEdge n W₁ → WeightedEdge n W₂)
    (hu : ∀ e, (f e).u = e.u) (hv : ∀ e, (f e).v = e.v)
    (p : Partition n) (es : List (WeightedEdge n W₁)) :
    edgePartitionFrom p (es.map f) = edgePartitionFrom p es := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, edgePartitionFrom_cons, hu, hv, ih]

private theorem edgePartition_map_tieBroken {n : ℕ} (es : List (WeightedEdge n ℕ))
    (idxs : List (Fin es.length)) :
    edgePartition (idxs.map fun i => es[i.val]) = edgePartition (idxs.map (tieBrokenEdge es)) := by
  rw [edgePartition, edgePartition,
    ← edgePartitionFrom_map_weight (W₁ := ℕ) (W₂ := ℕ)
      (fun e => ⟨e.u, e.v, 0⟩) (fun _ => rfl) (fun _ => rfl) (Partition.discrete n)
      (idxs.map fun i => es[i.val]),
    ← edgePartitionFrom_map_weight (W₁ := ℕ) (W₂ := ℕ)
      (fun e => ⟨e.u, e.v, 0⟩) (fun _ => rfl) (fun _ => rfl) (Partition.discrete n)
      (idxs.map (tieBrokenEdge es))]
  simp only [List.map_map, Function.comp_def, tieBrokenEdge]

private theorem exists_nodup_fin_of_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    ∃ idxs : List (Fin l₂.length), idxs.Nodup ∧ idxs.map (fun i => l₂[i.val]) = l₁ := by
  induction h with
  | slnil => exact ⟨[], List.nodup_nil, rfl⟩
  | cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨idxs.map Fin.succ, hnd.map (Fin.succ_injective _), ?_⟩
    simpa only [List.map_map, Function.comp_def, Fin.val_succ, List.getElem_cons_succ] using hmap
  | cons_cons a _ ih =>
    obtain ⟨idxs, hnd, hmap⟩ := ih
    refine ⟨⟨0, Nat.zero_lt_succ _⟩ :: idxs.map Fin.succ, List.nodup_cons.mpr ⟨?_, hnd.map
      (Fin.succ_injective _)⟩, ?_⟩
    · intro hmem
      obtain ⟨j, -, hj⟩ := List.mem_map.mp hmem
      exact Fin.succ_ne_zero j hj
    · simpa only [List.map_cons, List.map_map, Function.comp_def, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ] using congrArg (a :: ·) hmap

private theorem tieBroken_sel_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest (tieBrokenEdges es)
      (((List.finRange es.length).filter fun i : Fin es.length =>
          decide ((es[i.val]).u ≠ (es[i.val]).v ∧
            ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)).map
        (tieBrokenEdge es)) := by
  let selPred : Fin es.length → Bool := fun i =>
    decide ((es[i.val]).u ≠ (es[i.val]).v ∧
      ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)
  let selIdx : List (Fin es.length) := (List.finRange es.length).filter selPred
  let selTie : List (WeightedEdge n ℕ) := selIdx.map (tieBrokenEdge es)
  let K : List (WeightedEdge n ℕ) := kruskalEdges (tieBrokenEdges es)
  have hsorted := sortEdges_sorted (tieBrokenEdges es)
  have hperm_s := sortEdges_perm (tieBrokenEdges es)
  have hnodup_s : ((sortEdges (tieBrokenEdges es)).map WeightedEdge.weight).Nodup :=
    (hperm_s.map WeightedEdge.weight).nodup_iff.mpr (nodup_weights_tieBrokenEdges es)
  have hmem_K : ∀ i : Fin es.length, tieBrokenEdge es i ∈ K ↔ selPred i = true := by
    intro i
    have hi_mem : tieBrokenEdge es i ∈ sortEdges (tieBrokenEdges es) :=
      hperm_s.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange i))
    rw [show K = kruskalScan (Partition.discrete n) (sortEdges (tieBrokenEdges es)) from rfl,
      mem_kruskalScan_iff_of_sorted_nodup hsorted hnodup_s hi_mem]
    have hgraph_eq :
        toSimpleGraph ((sortEdges (tieBrokenEdges es)).filter
          fun f => decide (f.weight < (tieBrokenEdge es i).weight)) =
        strictLighterGraph es i := by
      have hpf : ((sortEdges (tieBrokenEdges es)).filter
          fun f => decide (f.weight < (tieBrokenEdge es i).weight)).Perm
          ((tieBrokenEdges es).filter
            fun f => decide (f.weight < (tieBrokenEdge es i).weight)) :=
        hperm_s.filter _
      rw [Perm.toSimpleGraph_eq hpf, ← toSimpleGraph_strictLighterEdges]
      ext a b
      rw [toSimpleGraph_adj, toSimpleGraph_adj]
      simp only [tieBrokenEdges, strictLighterEdges, List.mem_map, List.mem_filter,
        List.mem_filterMap, List.mem_finRange, true_and, WeightedEdge.sym2_eq, tieBrokenEdge]
      constructor
      · rintro ⟨⟨_, ⟨⟨j, rfl⟩, hlt⟩, hsym⟩, hne⟩
        refine ⟨⟨es[j.val], ⟨j, ?_⟩, hsym⟩, hne⟩
        have hne_j : (es[j.val]).u ≠ (es[j.val]).v := by
          rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        exact ite_eq_left ⟨hne_j, of_decide_eq_true hlt⟩
      · rintro ⟨⟨e, ⟨j, hj⟩, hsym⟩, hne⟩
        split_ifs at hj with hc
        · injection hj with he
          subst he
          exact ⟨⟨tieBrokenEdge es j, ⟨⟨j, rfl⟩, decide_eq_true hc.2⟩, hsym⟩, hne⟩
    rw [Bool.eq_false_iff, ne_eq, rel_edgePartition_iff_reachable, hgraph_eq]
    dsimp only [selPred, tieBrokenEdge]
    rw [decide_eq_true_iff]
    exact ⟨fun hn => ⟨fun heq => hn (heq ▸ SimpleGraph.Reachable.rfl), hn⟩, fun h => h.2⟩
  have hnodup_selTie : selTie.Nodup := by
    have hnd_idx : selIdx.Nodup := (List.nodup_finRange es.length).filter _
    refine hnd_idx.map fun i j hij => ?_
    have hw := congrArg WeightedEdge.weight hij
    exact Fin.ext (msfTieWeight_injective_of_lt i.isLt j.isLt hw).2
  have hnodup_K : K.Nodup :=
    (List.Nodup.of_map WeightedEdge.weight hnodup_s).sublist (kruskalScan_sublist _ _)
  have hperm_selTie : selTie.Perm K := by
    refine (List.perm_ext_iff_of_nodup hnodup_selTie hnodup_K).mpr fun e => ?_
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact (hmem_K i).mpr (List.mem_filter.mp hi).2
    · intro he
      have hsub := (kruskalEdges_subperm (tieBrokenEdges es)).subset he
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hsub
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange i, (hmem_K i).mp he⟩)
  have hKmin := kruskalEdges_isMinSpanningForest (tieBrokenEdges es)
  refine ⟨⟨hperm_selTie.subperm.trans hKmin.1.1,
    (Perm.isAcyclic_iff hperm_selTie).mpr hKmin.1.2.1,
    (Perm.edgePartition_eq hperm_selTie).trans hKmin.1.2.2⟩, fun F' hF' => ?_⟩
  rw [Perm.totalWeight_eq hperm_selTie]
  exact hKmin.2 F' hF'

/-- **Cycle-property threshold characterization of the canonical tie-broken MSF** [Kruskal1956]
[CLRS2009]: filtering `es` by non-loop non-reachability in `strictLighterGraph es i` yields an
exact minimum-weight spanning forest of `es` with respect to the original (possibly duplicate)
weights, handling parallel edges, self-loops, and disconnected components uniformly. -/
theorem canonicalThresholdMSF_isMinSpanningForest {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    IsMinSpanningForest es (canonicalThresholdMSF es) := by
  let selPred : Fin es.length → Bool := fun i =>
    decide ((es[i.val]).u ≠ (es[i.val]).v ∧
      ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v)
  let selIdx : List (Fin es.length) := (List.finRange es.length).filter selPred
  have hsel_eq : canonicalThresholdMSF es = selIdx.map (fun i => es[i.val]) := by
    dsimp only [canonicalThresholdMSF, selIdx, selPred]
    induction List.finRange es.length with
    | nil => rfl
    | cons i l ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hc : (es[i.val]).u ≠ (es[i.val]).v ∧
          ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v
      · rw [ite_eq_left hc, decide_eq_true hc, ite_eq_left rfl, List.map_cons, ih]
      · rw [ite_eq_right hc, decide_eq_false hc, ite_eq_right Bool.false_ne_true, ih]
  let selTie : List (WeightedEdge n ℕ) := selIdx.map (tieBrokenEdge es)
  have hmin_tie : IsMinSpanningForest (tieBrokenEdges es) selTie :=
    tieBroken_sel_isMinSpanningForest es
  have hfr : (List.finRange es.length).map (fun i => es[i.val]) = es :=
    List.ext_getElem (by simp) fun k hk _ => by simp
  have hsub_sel : (canonicalThresholdMSF es).Subperm es := by
    rw [hsel_eq]
    have hsub : (selIdx.map fun i : Fin es.length => es[i.val]).Sublist
        ((List.finRange es.length).map fun i : Fin es.length => es[i.val]) :=
      List.filter_sublist.map (fun i : Fin es.length => es[i.val])
    rw [hfr] at hsub
    exact hsub.subperm
  have hpart_sel : edgePartition (canonicalThresholdMSF es) = edgePartition selTie :=
    hsel_eq ▸ edgePartition_map_tieBroken es selIdx
  have hpart_es : edgePartition es = edgePartition (tieBrokenEdges es) := by
    conv_lhs => rw [← hfr]
    exact edgePartition_map_tieBroken es (List.finRange es.length)
  have hlen_sel : (canonicalThresholdMSF es).length = selTie.length := by simp [hsel_eq, selTie]
  have hacyc_sel : IsAcyclic (canonicalThresholdMSF es) := by
    rw [isAcyclic_iff, hpart_sel, hlen_sel]
    exact (isAcyclic_iff selTie).mp hmin_tie.1.2.1
  refine ⟨⟨hsub_sel, hacyc_sel, hpart_sel.trans (hmin_tie.1.2.2.trans hpart_es.symm)⟩,
    fun F' hF' => ?_⟩
  obtain ⟨l₁, hl₁_perm, hl₁_sub⟩ := hF'.1
  obtain ⟨idxF', hidxF'_nd, hidxF'_map⟩ := exists_nodup_fin_of_sublist hl₁_sub
  let F'tie : List (WeightedEdge n ℕ) := idxF'.map (tieBrokenEdge es)
  have hF'tie_sub : F'tie.Subperm (tieBrokenEdges es) :=
    List.subperm_of_subset (hidxF'_nd.map fun i j hij =>
      Fin.ext (msfTieWeight_injective_of_lt i.isLt j.isLt (congrArg WeightedEdge.weight hij)).2)
      fun e he => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        exact List.mem_map_of_mem (List.mem_finRange i)
  have hF'_part : edgePartition F' = edgePartition F'tie := by
    rw [← Perm.edgePartition_eq hl₁_perm, ← hidxF'_map]
    exact edgePartition_map_tieBroken es idxF'
  have hF'_len : F'.length = F'tie.length := by
    rw [← hl₁_perm.length_eq, ← hidxF'_map, List.length_map, List.length_map]
  have hF'tie_sf : IsSpanningForest (tieBrokenEdges es) F'tie :=
    ⟨hF'tie_sub,
      (isAcyclic_iff F'tie).mpr (by
        rw [← hF'_part, ← hF'_len]
        exact (isAcyclic_iff F').mp hF'.2.1),
      (hF'_part.symm.trans hF'.2.2).trans hpart_es⟩
  have hopt_tie := hmin_tie.2 F'tie hF'tie_sf
  have hselIdx_nd : selIdx.Nodup := (List.nodup_finRange es.length).filter _
  have hsum_sel : totalWeight (canonicalThresholdMSF es) =
      ∑ i ∈ selIdx.toFinset, (es[i.val]).weight := by
    rw [hsel_eq, totalWeight, List.map_map, List.sum_toFinset _ hselIdx_nd]
    rfl
  have hsum_F' : totalWeight F' = ∑ i ∈ idxF'.toFinset, (es[i.val]).weight := by
    rw [← Perm.totalWeight_eq hl₁_perm, ← hidxF'_map, totalWeight, List.map_map,
      List.sum_toFinset _ hidxF'_nd]
    rfl
  have hsum_selTie : totalWeight selTie =
      ∑ i ∈ selIdx.toFinset, msfTieWeight es.length (es[i.val]).weight i.val := by
    rw [totalWeight, List.map_map, List.sum_toFinset _ hselIdx_nd]
    rfl
  have hsum_F'tie : totalWeight F'tie =
      ∑ i ∈ idxF'.toFinset, msfTieWeight es.length (es[i.val]).weight i.val := by
    rw [totalWeight, List.map_map, List.sum_toFinset _ hidxF'_nd]
    rfl
  rw [hsum_sel, hsum_F']
  rw [hsum_selTie, hsum_F'tie] at hopt_tie
  exact sum_le_of_sum_msfTieWeight_le (fun i : Fin es.length => (es[i.val]).weight) hopt_tie

/-! ### Part 2: Deterministic `FL` Search and `L` / `LogspaceUniformNC 2` Decision for MSF -/

/-- Raw weighted undirected edge `(u, v, weight)` on natural-number vertex labels. -/
structure RawWeightedEdge where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- Nonnegative integer weight of the edge. -/
  weight : ℕ
deriving DecidableEq

/-- Binary encoding of `RawWeightedEdge` as framed `u`, framed `v`, and `weight`. -/
enc_structure encRawWeightedEdge : RawWeightedEdge logspace where
  u : encNat,
  v : encNat,
  weight : encNat

/-- Framed list of raw weighted undirected edges encoded in binary via `encRawWeightedEdge`. -/
abbrev encWeightedEdgeList : List RawWeightedEdge ↪ List Bool :=
  encList encRawWeightedEdge

/-- Weighted multigraph on `numVerts` vertices with raw edge list `edges` (allowing parallel edges,
self-loops, and duplicate weights). -/
structure RawWeightedMultigraph where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- List of weighted undirected edges. -/
  edges : List RawWeightedEdge
deriving DecidableEq

/-- Binary encoding of `RawWeightedMultigraph` as framed `numVerts` followed by
`encWeightedEdgeList`. -/
enc_structure encWeightedMultigraph : RawWeightedMultigraph logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList

/-- Encoded weighted multigraph instance on `numVerts` vertices with edge list `edges`
and queried edge index `queryIdx`. -/
structure WeightedGraphEdgeQuery where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list (allowing parallel edges, self-loops, and duplicate weights). -/
  edges : List RawWeightedEdge
  /-- Zero-based index of the queried edge in `edges`. -/
  queryIdx : ℕ

/-- Binary encoding of `WeightedGraphEdgeQuery` as framed `numVerts`, framed `edges`, and
`queryIdx`. -/
enc_structure encWeightedGraphEdgeQuery : WeightedGraphEdgeQuery logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  queryIdx : encNat

/-- Encoded weighted multigraph weight-threshold decision instance on `numVerts` vertices. -/
structure WeightedGraphWeightBound where
  /-- Number of vertices `n` (valid vertex indices are `< numVerts`). -/
  numVerts : ℕ
  /-- Edge list. -/
  edges : List RawWeightedEdge
  /-- Upper bound on the total weight of the minimum spanning forest. -/
  weightBound : ℕ

/-- Binary encoding of `WeightedGraphWeightBound` as framed `numVerts`, framed `edges`, and
`weightBound`. -/
enc_structure encWeightedGraphWeightBound : WeightedGraphWeightBound logspace where
  numVerts : encNat,
  edges : encWeightedEdgeList,
  weightBound : encNat

/-- Whether a raw weighted edge is a valid non-loop edge on `Fin numVerts`. -/
@[expose] def rawEdgeValid (numVerts : ℕ) (e : RawWeightedEdge) : Bool :=
  decide (e.u < numVerts ∧ e.v < numVerts ∧ e.u ≠ e.v)

/-- Endpoint vertex ID at occurrence slot `a < 2 * edges.length` (even slots read `u`, odd slots
read `v`). -/
@[expose] def rawEdgeEndpoint (edges : List RawWeightedEdge) (a : ℕ) : ℕ :=
  let e := edges.getD (a / 2) ⟨0, 0, 0⟩
  if a % 2 = 0 then e.u else e.v

/-- Whether edge `j` has strictly smaller quadratic tie-broken weight than edge `i`. -/
@[expose] def rawEdgeLighter (edges : List RawWeightedEdge) (j i : ℕ) : Bool :=
  decide (msfTieWeight edges.length (edges.getD j ⟨0, 0, 0⟩).weight j <
    msfTieWeight edges.length (edges.getD i ⟨0, 0, 0⟩).weight i)

/-- Adjacency predicate on `2 * edges.length` endpoint-occurrence vertices: connect distinct slots
with identical vertex IDs (equality edges) and connect the two endpoints `{2 * j, 2 * j + 1}` of
every valid non-loop edge `j` strictly lighter than `i`. -/
@[expose] def thresholdAdj (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) : Bool :=
  if a = b then false
  else if rawEdgeEndpoint edges a = rawEdgeEndpoint edges b then true
  else if a / 2 = b / 2 then
    rawEdgeValid numVerts (edges.getD (a / 2) ⟨0, 0, 0⟩) && rawEdgeLighter edges (a / 2) i
  else false

/-- Symmetry of `thresholdAdj`. -/
theorem thresholdAdj_symm (numVerts : ℕ) (edges : List RawWeightedEdge) (i a b : ℕ) :
    thresholdAdj numVerts edges i a b = thresholdAdj numVerts edges i b a := by
  unfold thresholdAdj
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte]
    by_cases hep : rawEdgeEndpoint edges a = rawEdgeEndpoint edges b
    · simp only [hep, ↓reduceIte]
    · have hep' : rawEdgeEndpoint edges b ≠ rawEdgeEndpoint edges a := Ne.symm hep
      simp only [hep, hep', ↓reduceIte]
      by_cases hd : a / 2 = b / 2
      · simp only [hd, ↓reduceIte]
      · have hd' : b / 2 ≠ a / 2 := Ne.symm hd
        simp only [hd, hd', ↓reduceIte]

/-- Polynomial-size (`2 * edges.length` vertices, independent of binary `numVerts`) `USTCON`
instance testing whether the endpoints of edge `i` are connected via strictly lighter valid edges
of `edges`. -/
@[expose] def thresholdUSTCON (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : USTCONInstance :=
  if hi : i < edges.length then
    { n := 2 * edges.length
      adj := fun a b => thresholdAdj numVerts edges i a.val b.val
      symm := fun a b => thresholdAdj_symm numVerts edges i a.val b.val
      loopless := fun a => by simp [thresholdAdj]
      s := ⟨2 * i, by omega⟩
      t := ⟨2 * i + 1, by omega⟩ }
  else
    USTCONInstance.edgeTwo

/-- Canonical MSF indicator bit for edge `i` of `(numVerts, edges)`: `true` iff `i < edges.length`,
edge `i` is a valid non-loop edge on `Fin numVerts`, and its endpoints are disconnected in the
strictly lighter subgraph (`thresholdUSTCON numVerts edges i ∉ USTCON`). -/
@[expose] def canonicalMSFEdgeSelected (numVerts : ℕ) (edges : List RawWeightedEdge)
    (i : ℕ) : Bool :=
  if hi : i < edges.length then
    rawEdgeValid numVerts edges[i] &&
      !(edgePartition (graphEdges (thresholdUSTCON numVerts edges i).graph
        (fun _ => ()))).rel
        (thresholdUSTCON numVerts edges i).s (thresholdUSTCON numVerts edges i).t
  else false

/-- Canonical `edges.length`-bit indicator mask of the unique tie-broken minimum spanning forest
of `(numVerts, edges)`. -/
@[expose] def canonicalMSFMask (numVerts : ℕ) (edges : List RawWeightedEdge) : List Bool :=
  (List.range edges.length).map (canonicalMSFEdgeSelected numVerts edges)

/-- Total weight of the edges selected by `canonicalMSFMask numVerts edges`. -/
@[expose] def canonicalMSFWeight (numVerts : ℕ) (edges : List RawWeightedEdge) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i then
      (edges.getD i ⟨0, 0, 0⟩).weight
    else 0).sum

/-- Decision problem: queried edge `q.queryIdx` belongs to the canonical minimum spanning forest
of `(q.numVerts, q.edges)`. -/
@[expose] def MinSpanningForestEdgeMem : Set WeightedGraphEdgeQuery :=
  {q | canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx = true}

/-- Decision problem: the canonical minimum spanning forest of `(inst.numVerts, inst.edges)` has
total weight at most `inst.weightBound`. -/
@[expose] def MinSpanningForestWeightLe : Set WeightedGraphWeightBound :=
  {inst | canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound}

private theorem rawEdges_getD {n : ℕ} (es : List (WeightedEdge n ℕ)) (j : Fin es.length) :
    (es.map fun e => (⟨e.u.val, e.v.val, e.weight⟩ : RawWeightedEdge)).getD j.val ⟨0, 0, 0⟩ =
      ⟨(es[j.val]).u.val, (es[j.val]).v.val, (es[j.val]).weight⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
  rfl

private theorem thresholdUSTCON_reachable_imp {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
    let J : USTCONInstance :=
      { n := 2 * raw.length
        adj := fun a b => thresholdAdj n raw i.val a.val b.val
        symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
        loopless := fun a => by simp [thresholdAdj]
        s := ⟨2 * i.val, by rw [List.length_map]; omega⟩
        t := ⟨2 * i.val + 1, by rw [List.length_map]; omega⟩ }
    J.graph.Reachable J.s J.t →
      (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  intro raw J
  have hlen : raw.length = es.length := List.length_map _
  have hraw_get := rawEdges_getD es
  have hep_lt : ∀ a : Fin (2 * raw.length), rawEdgeEndpoint raw a.val < n := fun a => by
    dsimp only [rawEdgeEndpoint]
    rw [hraw_get ⟨a.val / 2, by omega⟩]
    split_ifs
    · exact (es[a.val / 2]'(by omega)).u.isLt
    · exact (es[a.val / 2]'(by omega)).v.isLt
  have hep_fin : ∀ a : Fin (2 * raw.length),
      (⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ : Fin n) =
        if a.val % 2 = 0 then (es[a.val / 2]'(by omega)).u else (es[a.val / 2]'(by omega)).v := by
    intro a
    apply Fin.ext
    dsimp only [rawEdgeEndpoint]
    rw [hraw_get ⟨a.val / 2, by omega⟩]
    split_ifs <;> rfl
  have hJs : (⟨rawEdgeEndpoint raw J.s.val, hep_lt J.s⟩ : Fin n) = (es[i.val]).u := by
    rw [hep_fin J.s, ite_eq_left (show J.s.val % 2 = 0 by dsimp only [J]; omega)]
    exact congrArg WeightedEdge.u (by simp only [J, show (2 * i.val) / 2 = i.val by omega])
  have hJt : (⟨rawEdgeEndpoint raw J.t.val, hep_lt J.t⟩ : Fin n) = (es[i.val]).v := by
    rw [hep_fin J.t, ite_eq_right (show J.t.val % 2 ≠ 0 by dsimp only [J]; omega)]
    exact congrArg WeightedEdge.v (by simp only [J, show (2 * i.val + 1) / 2 = i.val by omega])
  rintro ⟨w⟩
  have hwalk : ∀ {a b : Fin (2 * raw.length)}, J.graph.Walk a b →
      (strictLighterGraph es i).Reachable
        ⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a b c hadj _ ih =>
      have hadj' : thresholdAdj n raw i.val a.val b.val = true := hadj
      dsimp only [thresholdAdj] at hadj'
      by_cases hab : a.val = b.val
      · simp only [hab, ↓reduceIte, Bool.false_eq_true] at hadj'
      · simp only [hab, ↓reduceIte] at hadj'
        by_cases hep : rawEdgeEndpoint raw a.val = rawEdgeEndpoint raw b.val
        · exact (show (⟨rawEdgeEndpoint raw a.val, hep_lt a⟩ : Fin n) =
              ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ from Fin.ext hep) ▸ ih
        · simp only [hep, ↓reduceIte] at hadj'
          by_cases hdiv : a.val / 2 = b.val / 2
          · simp only [hdiv, ↓reduceIte, Bool.and_eq_true] at hadj'
            obtain ⟨hval, hlt⟩ := hadj'
            let j : Fin es.length := ⟨b.val / 2, by omega⟩
            have hne_j : (es[j.val]).u ≠ (es[j.val]).v := by
              dsimp only [rawEdgeValid] at hval
              rw [show raw.getD (b.val / 2) ⟨0, 0, 0⟩ = raw.getD j.val ⟨0, 0, 0⟩ from rfl,
                hraw_get j] at hval
              exact fun h => (of_decide_eq_true hval).2.2 (congrArg Fin.val h)
            have hlt_j : msfTieWeight es.length (es[j.val]).weight j.val <
                msfTieWeight es.length (es[i.val]).weight i.val := by
              dsimp only [rawEdgeLighter] at hlt
              have hlt' := of_decide_eq_true hlt
              rw [show raw.getD (b.val / 2) ⟨0, 0, 0⟩ = raw.getD j.val ⟨0, 0, 0⟩ from rfl,
                hraw_get j, hraw_get i] at hlt'
              simpa only [hlen] using hlt'
            have hstep : (strictLighterGraph es i).Adj
                ⟨rawEdgeEndpoint raw a.val, hep_lt a⟩
                ⟨rawEdgeEndpoint raw b.val, hep_lt b⟩ := by
              rw [strictLighterGraph, SimpleGraph.fromRel_adj]
              refine ⟨fun h => hep (congrArg Fin.val h), Or.inl ⟨j, hne_j, hlt_j, ?_⟩⟩
              rw [hep_fin a, hep_fin b]
              rcases Nat.mod_two_eq_zero_or_one a.val with ha0 | ha1 <;>
                rcases Nat.mod_two_eq_zero_or_one b.val with hb0 | hb1
              · omega
              · left
                simp only [ha0, hb1, one_ne_zero, ↓reduceIte]
                exact ⟨congrArg WeightedEdge.u (by simp only [hdiv, j]), rfl⟩
              · right
                simp only [ha1, hb0, one_ne_zero, ↓reduceIte]
                exact ⟨rfl, congrArg WeightedEdge.v (by simp only [hdiv, j])⟩
              · omega
            exact hstep.reachable.trans ih
          · simp only [hdiv, ↓reduceIte, Bool.false_eq_true] at hadj'
  simpa only [hJs, hJt] using hwalk w

private theorem thresholdUSTCON_reachable_of {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
    let J : USTCONInstance :=
      { n := 2 * raw.length
        adj := fun a b => thresholdAdj n raw i.val a.val b.val
        symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
        loopless := fun a => by simp [thresholdAdj]
        s := ⟨2 * i.val, by rw [List.length_map]; omega⟩
        t := ⟨2 * i.val + 1, by rw [List.length_map]; omega⟩ }
    (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v →
      J.graph.Reachable J.s J.t := by
  intro raw J
  have hlen : raw.length = es.length := List.length_map _
  have hraw_get := rawEdges_getD es
  have hu_ep (j : Fin es.length) : rawEdgeEndpoint raw (2 * j.val) = (es[j.val]).u.val := by
    dsimp only [rawEdgeEndpoint]
    rw [Nat.mul_div_right _ two_pos, Nat.mul_mod_right, ite_eq_left rfl, hraw_get j]
  have hv_ep (j : Fin es.length) : rawEdgeEndpoint raw (2 * j.val + 1) = (es[j.val]).v.val := by
    dsimp only [rawEdgeEndpoint]
    rw [show (2 * j.val + 1) / 2 = j.val by omega, show (2 * j.val + 1) % 2 = 1 by omega,
      ite_eq_right one_ne_zero, hraw_get j]
  have heq_reach : ∀ a b : Fin (2 * raw.length),
      rawEdgeEndpoint raw a.val = rawEdgeEndpoint raw b.val → J.graph.Reachable a b := by
    intro a b hep
    by_cases hab : a = b
    · exact hab ▸ SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      change thresholdAdj n raw i.val a.val b.val = true
      dsimp only [thresholdAdj]
      rw [ite_eq_right (fun h => hab (Fin.ext h)), ite_eq_left hep]
  rintro ⟨w⟩
  have hwalk : ∀ {x y : Fin n}, (strictLighterGraph es i).Walk x y →
      ∀ a b : Fin (2 * raw.length),
        rawEdgeEndpoint raw a.val = x.val → rawEdgeEndpoint raw b.val = y.val →
        J.graph.Reachable a b := by
    intro x y p
    induction p with
    | nil =>
      intro a b ha hb
      exact heq_reach a b (ha.trans hb.symm)
    | @cons x y z hadj _ ih =>
      intro a b ha hb
      rw [strictLighterGraph, SimpleGraph.fromRel_adj] at hadj
      have hex : ∃ j : Fin es.length, (es[j.val]).u ≠ (es[j.val]).v ∧
          msfTieWeight es.length (es[j.val]).weight j.val <
            msfTieWeight es.length (es[i.val]).weight i.val ∧
          (((es[j.val]).u = x ∧ (es[j.val]).v = y) ∨
            ((es[j.val]).u = y ∧ (es[j.val]).v = x)) := by
        rcases hadj.2 with ⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩
        · exact ⟨j, h1, h2, h3⟩
        · exact ⟨j, h1, h2, h3.symm⟩
      obtain ⟨j, hne_j, hlt_j, hpair⟩ := hex
      let uSlot : Fin (2 * raw.length) := ⟨2 * j.val, by omega⟩
      let vSlot : Fin (2 * raw.length) := ⟨2 * j.val + 1, by omega⟩
      have huv_adj : J.graph.Adj uSlot vSlot := by
        change thresholdAdj n raw i.val uSlot.val vSlot.val = true
        dsimp only [thresholdAdj]
        have hne_ep : rawEdgeEndpoint raw uSlot.val ≠ rawEdgeEndpoint raw vSlot.val := by
          rw [hu_ep j, hv_ep j]
          exact fun h => hne_j (Fin.ext h)
        rw [ite_eq_right (show uSlot.val ≠ vSlot.val by dsimp only [uSlot, vSlot]; omega),
          ite_eq_right hne_ep,
          ite_eq_left (show uSlot.val / 2 = vSlot.val / 2 by dsimp only [uSlot, vSlot]; omega),
          Bool.and_eq_true, show uSlot.val / 2 = j.val from Nat.mul_div_right _ two_pos]
        refine ⟨?_, ?_⟩
        · dsimp only [rawEdgeValid]
          rw [hraw_get j, decide_eq_true_iff]
          exact ⟨(es[j.val]).u.isLt, (es[j.val]).v.isLt, fun h => hne_j (Fin.ext h)⟩
        · dsimp only [rawEdgeLighter]
          rw [hraw_get j, hraw_get i, decide_eq_true_iff]
          simpa only [hlen] using hlt_j
      rcases hpair with ⟨hux, hvy⟩ | ⟨huy, hvx⟩
      · exact (heq_reach a uSlot (ha.trans (by rw [hu_ep j, hux]))).trans
          (huv_adj.reachable.trans (ih vSlot b ((hv_ep j).trans (by rw [hvy])) hb))
      · exact (heq_reach a vSlot (ha.trans (by rw [hv_ep j, hvx]))).trans
          (huv_adj.symm.reachable.trans (ih uSlot b ((hu_ep j).trans (by rw [huy])) hb))
  exact hwalk w J.s J.t (hu_ep i) (hv_ep i)

/-- Exact equivalence between `canonicalMSFMask` on raw edge lists and `canonicalThresholdMSF` on
`List (WeightedEdge n ℕ)`. -/
theorem canonicalMSFMask_map_weightedEdges {n : ℕ} (es : List (WeightedEdge n ℕ))
    (i : Fin es.length) :
    (canonicalMSFMask n (es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩)).getD i.val false = true ↔
      (es[i.val]).u ≠ (es[i.val]).v ∧
        ¬ (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
  let raw : List RawWeightedEdge := es.map fun e => ⟨e.u.val, e.v.val, e.weight⟩
  have hlen : raw.length = es.length := List.length_map _
  have hi : i.val < raw.length := by
    rw [hlen]
    exact i.isLt
  have hget : (canonicalMSFMask n raw).getD i.val false =
      canonicalMSFEdgeSelected n raw i.val := by
    rw [canonicalMSFMask, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hget, canonicalMSFEdgeSelected, dite_eq_left hi]
  have hraw_i : raw[i.val]'hi = ⟨(es[i.val]).u.val, (es[i.val]).v.val, (es[i.val]).weight⟩ := by
    simp [raw]
  let I := thresholdUSTCON n raw i.val
  have hpart : (edgePartition (graphEdges I.graph (fun _ => ()))).rel I.s I.t = true ↔
      I.graph.Reachable I.s I.t := by
    rw [rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges]
  have hreach_iff : I.graph.Reachable I.s I.t ↔
      (strictLighterGraph es i).Reachable (es[i.val]).u (es[i.val]).v := by
    have hI_eq : I =
        { n := 2 * raw.length
          adj := fun a b => thresholdAdj n raw i.val a.val b.val
          symm := fun a b => thresholdAdj_symm n raw i.val a.val b.val
          loopless := fun a => by simp [thresholdAdj]
          s := ⟨2 * i.val, by omega⟩
          t := ⟨2 * i.val + 1, by omega⟩ } := by
      dsimp only [I, thresholdUSTCON]
      rw [dite_eq_left hi]
    rw [hI_eq]
    exact ⟨thresholdUSTCON_reachable_imp es i, thresholdUSTCON_reachable_of es i⟩
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hpart, hreach_iff, hraw_i,
    rawEdgeValid, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨_, _, hne⟩, hnr⟩
    exact ⟨fun h => hne (congrArg Fin.val h), hnr⟩
  · rintro ⟨hne, hnr⟩
    exact ⟨⟨(es[i.val]).u.isLt, (es[i.val]).v.isLt, fun h => hne (Fin.ext h)⟩, hnr⟩

section LogSpaceMSF

open _root_.Turing.MultiTapeTM.ComputableInSpace

private theorem bits_getElem?_getD_eq_testBit (n k : ℕ) :
    n.bits[k]?.getD false = n.testBit k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b m h ih =>
    rw [Nat.bits_append_bit m b h]
    cases k with
    | zero => simp
    | succ k => simp [ih k, Nat.testBit_bit_succ]

private theorem mod_two_pow_succ_eq (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + if n.testBit k then 2 ^ k else 0 := by
  have h1 : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
    have hdiv := Nat.div_add_mod n (2 ^ k)
    have hq := Nat.div_add_mod (n / 2 ^ k) 2
    have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (Nat.two_pow_pos k)
    have hq2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ two_pos
    have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ (k + 1) := by
      have hq2' : (n / 2 ^ k) % 2 ≤ 1 := by omega
      have hmul : 2 ^ k * ((n / 2 ^ k) % 2) ≤ 2 ^ k := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ k) hq2'
      rw [pow_succ]; omega
    have heq : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
      calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := hdiv.symm
        _ = 2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [hq]
        _ = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
            rw [pow_succ]; ring
    conv_lhs => rw [heq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h2 : (n / 2 ^ k) % 2 = if n.testBit k then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h0 | h1'
    · simp [h0]
    · simp [h1']
  rw [h1, h2]
  split_ifs <;> simp

private def natLtStep (p : (ℕ × Bool) × (ℕ × ℕ)) : Option (ℕ × Bool) :=
  let ((k, lt), (a, b)) := p
  let ba := (encNat a)[k]?
  let bb := (encNat b)[k]?
  if ba.isNone && bb.isNone then none
  else
    let x := ba.getD false
    let y := bb.getD false
    some (k + 1, if x != y then y else lt)

private theorem length_encOption_encBool_le (o : Option Bool) :
    (encOption encBool o).length ≤ 3 := by
  rcases o with _ | b <;> simp

private theorem natLtStep_inSpace :
    ComputableInSpace natLtStep
      (encProd (encProd encNat encBool) (encProd encNat encNat))
      (encOption (encProd encNat encBool))
      (fun p => (encProd encNat encBool p.fst).length +
        Nat.log2 (encProd encNat encNat p.snd).length) := by
  have hcov : CoversContext (encProd encNat encBool) (encProd encNat encNat)
      (fun p => (encProd encNat encBool p.fst).length +
        Nat.log2 (encProd encNat encNat p.snd).length) := .refl _
  have hreg := budget_registers hcov
  have hk := fst' hreg
  have hlt := snd' hreg
  have hbit {f : ℕ × ℕ → ℕ}
      (hf : ComputableInLogSpace f (encProd encNat encNat) encNat) :
      ComputableInSpace (fun p : (ℕ × Bool) × (ℕ × ℕ) => (encNat (f p.snd))[p.fst.fst]?)
        (encProd (encProd encNat encBool) (encProd encNat encNat)) (encOption encBool)
        (fun p => (encProd encNat encBool p.fst).length +
          Nat.log2 (encProd encNat encNat p.snd).length) := by
    have hlog : ComputableInLogSpace
        (fun p : (ℕ × Bool) × (ℕ × ℕ) => (encNat (f p.snd), p.fst.fst))
        (encProd (encProd encNat encBool) (encProd encNat encNat)) (encProd encBits encNat) :=
      ComputableInLogSpace.pair
        ((ComputableInLogSpace.of_eq (f := fun n : ℕ => encNat n) fun _ => rfl).comp
          (hf.comp (ComputableInLogSpace.snd (encProd encNat encBool) (encProd encNat encNat))))
        ((ComputableInLogSpace.fst encNat encBool).comp
          (ComputableInLogSpace.fst (encProd encNat encBool) (encProd encNat encNat)))
    exact (computableInLogSpace_bitsGetElem?.comp hlog).inSpace_context ⟨2, fun p => by
      have ho := length_encOption_encBool_le ((encNat (f p.snd))[p.fst.fst]?)
      simp only [Function.comp_apply, length_encProd, encBool_apply, List.length_singleton]
      omega⟩
  have hba := hbit (ComputableInLogSpace.fst encNat encNat)
  have hbb := hbit (ComputableInLogSpace.snd encNat encNat)
  have hstop : ComputableInSpace
      (fun p : (ℕ × Bool) × (ℕ × ℕ) =>
        (encNat p.snd.fst)[p.fst.fst]?.isNone && (encNat p.snd.snd)[p.fst.fst]?.isNone)
      (encProd (encProd encNat encBool) (encProd encNat encNat)) encBool
      (fun p => (encProd encNat encBool p.fst).length +
        Nat.log2 (encProd encNat encNat p.snd).length) :=
    budget_boolAnd (budget_finite Option.isNone hba) (budget_finite Option.isNone hbb)
  have hx := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hba
  have hy := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hbb
  have hnextLt := budget_ite
    (budget_finite (encC := encBool) (fun q : Bool × Bool => q.fst != q.snd) (budget_prod hx hy))
    hy hlt
  have hnext := budget_optionSome (budget_prod (budget_natSucc hk) hnextLt)
  exact (budget_ite hstop (budget_const none) hnext).of_enc_eq fun _ => rfl

private theorem computableInLogSpace_natLt :
    ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.fst < p.snd))
      (encProd encNat encNat) encBool := by
  let traj (p : ℕ × ℕ) (j : ℕ) : ℕ × Bool := (j, decide (p.fst % 2 ^ j < p.snd % 2 ^ j))
  let steps (p : ℕ × ℕ) : ℕ := max p.fst.bits.length p.snd.bits.length
  have hloop := ComputableInSpace.loopWith (encA := encProd encNat encNat)
    (encR := encProd encNat encBool) (step := natLtStep) (init := fun _ => (0, false))
    (S := fun _ => 0) (B := fun p => 3 * (Nat.log2 (encProd encNat encNat p).length + 2))
    traj steps (budget_const (0, false)) natLtStep_inSpace
    (fun p => by simp [traj, Nat.mod_one])
    (fun p j hj => by
      dsimp only [natLtStep, traj]
      have hne : ¬ ((encNat p.fst)[j]?.isNone && (encNat p.snd)[j]?.isNone) = true := by
        simp only [encNat_apply, Bool.and_eq_true, Option.isNone_iff_eq_none,
          List.getElem?_eq_none_iff]
        dsimp only [steps] at hj
        omega
      rw [ite_eq_right hne]
      congr 1
      congr 1
      rw [encNat_apply, encNat_apply, bits_getElem?_getD_eq_testBit, bits_getElem?_getD_eq_testBit,
        mod_two_pow_succ_eq, mod_two_pow_succ_eq]
      have h1 : p.fst % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      have h2 : p.snd % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      cases p.fst.testBit j <;> cases p.snd.testBit j
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, add_zero]
        exact (decide_eq_true (by omega)).symm
      · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
          ↓reduceIte, add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        exact (Nat.add_lt_add_iff_right (k := 2 ^ j)).symm)
    (fun p => by
      dsimp only [natLtStep, traj, encNat_apply]
      have h1 : p.fst.bits[steps p]? = none := List.getElem?_eq_none (le_max_left _ _)
      have h2 : p.snd.bits[steps p]? = none := List.getElem?_eq_none (le_max_right _ _)
      simp [h1, h2])
    (fun p j hj => by
      have hj_le : j ≤ (encProd encNat encNat p).length := by
        have hlen := length_encProd (enc₁ := encNat) (enc₂ := encNat) p
        dsimp only [steps] at hj
        simp only [encNat_apply] at hlen
        omega
      have hnat := length_encNat_le_log2 hj_le
      dsimp only [traj]
      rw [length_encProd (enc₁ := encNat) (enc₂ := encBool)]
      simp only [encBool_apply, List.length_singleton]
      omega)
  have hres : ComputableInSpace (fun p : ℕ × ℕ => (traj p (steps p)).snd)
      (encProd encNat encNat) encBool (fun p => Nat.log2 (encProd encNat encNat p).length) :=
    (snd' hloop).weaken ⟨10, fun p => by dsimp only; omega⟩
  refine hres.computableInLogSpace.congr_fun fun p => ?_
  dsimp only [traj]
  have h1 : p.fst < 2 ^ steps p :=
    (Nat.lt_size_self p.fst).trans_le (Nat.pow_le_pow_right two_pos
      (by rw [← Nat.size_eq_bits_len]; exact le_max_left _ _))
  have h2 : p.snd < 2 ^ steps p :=
    (Nat.lt_size_self p.snd).trans_le (Nat.pow_le_pow_right two_pos
      (by rw [← Nat.size_eq_bits_len]; exact le_max_right _ _))
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem computableInLogSpace_listGetElem?_nat {β : Type} (enc : β ↪ List Bool) :
    ComputableInLogSpace (fun p : List β × ℕ => p.fst[p.snd]?)
      (encProd (encList enc) encNat) (encOption enc) := by
  have hlenU : ComputableInLogSpace (fun p : List β × ℕ => p.fst.length)
      (encProd (encList enc) encNat) encUnary :=
    ComputableInLogSpace.listLength.comp (ComputableInLogSpace.fst (encList enc) encNat)
  have hlenN : ComputableInLogSpace (fun p : List β × ℕ => p.fst.length)
      (encProd (encList enc) encNat) encNat :=
    hlenU.unaryToBinary_inSpace.computableInLogSpace
  have hinB : ComputableInLogSpace (fun p : List β × ℕ => decide (p.snd < p.fst.length))
      (encProd (encList enc) encNat) encBool :=
    computableInLogSpace_natLt.comp (ComputableInLogSpace.pair
      (ComputableInLogSpace.snd (encList enc) encNat) hlenN)
  have hclampN : ComputableInLogSpace
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0)
      (encProd (encList enc) encNat) encNat :=
    ComputableInLogSpace.ite_decide hinB (ComputableInLogSpace.snd (encList enc) encNat)
      (ComputableInLogSpace.const 0)
  have hclamp_poly : PolyBounded (fun p : List β × ℕ => (encProd (encList enc) encNat p).length)
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      have hl : p.fst.length ≤ (encList enc p.fst).length := by
        induction p.fst with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, encList_cons, List.length_append, length_delimit]; omega
      have hp := length_le_encProd_left (encList enc) encNat p
      split_ifs
      · simp; omega
      · simp
  have hclampU : ComputableInLogSpace
      (fun p : List β × ℕ => if p.snd < p.fst.length then p.snd else 0)
      (encProd (encList enc) encNat) encUnary :=
    hclampN.toUnary_of_polyBounded hclamp_poly
  have hget : ComputableInLogSpace
      (fun p : List β × ℕ => p.fst[if p.snd < p.fst.length then p.snd else 0]?)
      (encProd (encList enc) encNat) (encOption enc) :=
    ComputableInLogSpace.getElem?' (ComputableInLogSpace.fst (encList enc) encNat) hclampU
  refine (ComputableInLogSpace.ite_decide hinB hget (ComputableInLogSpace.const none)).congr_fun
    fun p => ?_
  by_cases h : p.snd < p.fst.length
  · simp [h]
  · simp only [h, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private structure StreamRangeState where
  idx : ℕ
  bound : ℕ
  pre : List Bool
  cfg : Universal.SCfg

private enc_structure encStreamRangeState : StreamRangeState where
  idx : encNat, bound : encNat, pre : encBits, cfg : Universal.eCfg

private def srVpos (s : StreamRangeState) : ℕ := s.cfg.inputPos - 1

private def srQuery (s : StreamRangeState) : ℕ := srVpos s - s.pre.length

private def srSymbol (s : StreamRangeState) (b : Option Bool) : Option Bool :=
  if srVpos s < s.pre.length then some (s.pre.getD (srVpos s) false) else b

private def srMachine (d : Universal.Desc) : QueryMachine StreamRangeState where
  init := ⟨0, 0, delimit [], Universal.init d⟩
  query := srQuery
  next p :=
    if p.fst.cfg.state.isNone then
      ⟨p.fst.idx + 1, p.fst.bound, delimit (encNat (p.fst.idx + 1)), Universal.init d⟩
    else
      ⟨p.fst.idx, p.fst.bound, p.fst.pre,
        (VirtualWord.Native.machine d).next (p.fst.cfg, srSymbol p.fst p.snd)⟩
  emit p :=
    if p.fst.cfg.state.isNone then []
    else (VirtualWord.Native.machine d).emit (p.fst.cfg, srSymbol p.fst p.snd)
  halted s := decide (s.bound ≤ s.idx)
  finish _ := []

private theorem srSymbol_read (w : List Bool) (s : StreamRangeState) :
    srSymbol s (w[srQuery s]?) = (s.pre ++ w)[srVpos s]? := by
  unfold srSymbol srQuery
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h)]

private theorem sr_parts_inSpace (d : Universal.Desc) :
    ComputableInSpace (srMachine d).query encStreamRangeState encNat
      (fun s => (encStreamRangeState s).length) ∧
    ComputableInSpace (srMachine d).next (QueryMachine.encStateRead encStreamRangeState)
      encStreamRangeState (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) ∧
    ComputableInSpace (srMachine d).emit (QueryMachine.encStateRead encStreamRangeState) encBits
      (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) ∧
    ComputableInSpace (srMachine d).halted encStreamRangeState encBool
      (fun s => (encStreamRangeState s).length) ∧
    ComputableInSpace (srMachine d).finish encStreamRangeState encBits
      (fun s => (encStreamRangeState s).length) := by
  obtain ⟨-, hn, he, hh, -⟩ := VirtualWord.Native.components_inSpace d
  have hbitsLen : ComputableInSpace (fun l : List Bool => l.length) encBits encNat
      (fun l => (encBits l).length) := of_inO ComputableInO.lengthNat
  have hid := budget_id (enc := encStreamRangeState) (.refl _)
  have hq : ComputableInSpace (srMachine d).query encStreamRangeState encNat
      (fun s => (encStreamRangeState s).length) :=
    budget_natSub
      (budget_natPred (Universal.eCfg_inputPos_budget (encStreamRangeState_cfg_budget hid)))
      (budget_comp_linear hbitsLen (encStreamRangeState_pre_budget hid))
  have hhlt : ComputableInSpace (srMachine d).halted encStreamRangeState encBool
      (fun s => (encStreamRangeState s).length) :=
    budget_natLe (encStreamRangeState_bound_budget hid) (encStreamRangeState_idx_budget hid)
  have hfin : ComputableInSpace (srMachine d).finish encStreamRangeState encBits
      (fun s => (encStreamRangeState s).length) := budget_const []
  have hp := fst encStreamRangeState (encOption encBool)
  have hb := snd encStreamRangeState (encOption encBool)
  have hidx := encStreamRangeState_idx_budget hp
  have hbound := encStreamRangeState_bound_budget hp
  have hpre := encStreamRangeState_pre_budget hp
  have hcfg := encStreamRangeState_cfg_budget hp
  have hvpos := budget_natPred (Universal.eCfg_inputPos_budget hcfg)
  have hlt := budget_natLt hvpos (budget_comp_linear hbitsLen hpre)
  have hsym : ComputableInSpace (fun p : StreamRangeState × Option Bool => srSymbol p.fst p.snd)
      (QueryMachine.encStateRead encStreamRangeState) (encOption encBool)
      (fun p => (QueryMachine.encStateRead encStreamRangeState p).length) :=
    (budget_ite hlt (budget_optionSome (budget_comp_linear (bitsGetD false)
      (budget_prod hpre hvpos))) hb).of_enc_eq fun p => by
      unfold srSymbol srVpos
      by_cases h : p.fst.cfg.inputPos - 1 < p.fst.pre.length <;> simp [h]
  have hin := budget_prod hcfg hsym
  have hidx1 := budget_natSucc hidx
  have hnext_done := encStreamRangeState_mk_budget hidx1 hbound
    (budget_comp_linear (ComputableInSpace.delimit encNat) hidx1) (budget_const (Universal.init d))
  have hnext_run := encStreamRangeState_mk_budget hidx hbound hpre (budget_comp_linear hn hin)
  have hnext := (budget_ite (budget_comp_linear hh hcfg) hnext_done hnext_run).of_enc_eq
    fun _ => rfl
  have hemit := (budget_ite (budget_comp_linear hh hcfg) (budget_const [])
    (budget_comp_linear he hin)).of_enc_eq fun _ => rfl
  exact ⟨hq, hnext, hemit, hhlt, hfin⟩

private theorem srMachine_run_spec {α : Type} {encA : α ↪ List Bool}
    (d : Universal.Desc) (count : α → ℕ) (τ : α → ℕ → ℕ)
    (hrun_f : ∀ a i t, t < τ a i →
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t).state.isNone = false)
    (hhalt_f : ∀ a i,
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) (τ a i)).state.isNone =
        true) :
    let M := srMachine d
    let stageState (a : α) (i t : ℕ) : StreamRangeState :=
      ⟨i, count a, delimit (encNat i),
        (VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t⟩
    let prefixTime (a : α) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, (τ a i + 1)
    (∀ a m, m ≤ count a →
      M.runFrom (encA a) (stageState a 0 0) (prefixTime a m) = stageState a m 0) ∧
    (∀ a u, u < prefixTime a (count a) →
      ∃ i < count a, ∃ t ≤ τ a i, u = prefixTime a i + t) ∧
    (∀ a i, i < count a → ∀ t ≤ τ a i,
      M.runFrom (encA a) (stageState a 0 0) (prefixTime a i + t) = stageState a i t) := by
  intro M stageState prefixTime
  have hstep_inner (a : α) {i : ℕ} (hi : i < count a) (t : ℕ) (ht : t ≤ τ a i) :
      M.runFrom (encA a) (stageState a i 0) t = stageState a i t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega), QueryMachine.step]
      have hnh : M.halted (stageState a i t) = false := by
        change decide (count a ≤ i) = false
        simp [Nat.not_le.mpr hi]
      have hnr := hrun_f a i t (by omega)
      rw [ite_eq_right (Bool.eq_false_iff.mp hnh)]
      change (srMachine d).next (stageState a i t, (encA a)[srQuery (stageState a i t)]?) = _
      dsimp only [srMachine, stageState]
      rw [ite_eq_right (Bool.eq_false_iff.mp hnr), srSymbol_read,
        QueryMachine.run_succ, QueryMachine.step]
      have hmh : (VirtualWord.Native.machine d).halted
          ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t) = false := hnr
      rw [ite_eq_right (Bool.eq_false_iff.mp hmh)]
      rfl
  have hrun_prefix (a : α) (m : ℕ) (hm : m ≤ count a) :
      M.runFrom (encA a) (stageState a 0 0) (prefixTime a m) = stageState a m 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hpt : prefixTime a (m + 1) = prefixTime a m + (τ a m + 1) :=
        Finset.sum_range_succ _ m
      rw [hpt, QueryMachine.runFrom_add, ih (by omega), QueryMachine.runFrom_succ,
        hstep_inner a (by omega) (τ a m) le_rfl, QueryMachine.step]
      have hnh : M.halted (stageState a m (τ a m)) = false := by
        change decide (count a ≤ m) = false
        simp [Nat.not_le.mpr (by omega : m < count a)]
      rw [ite_eq_right (Bool.eq_false_iff.mp hnh)]
      dsimp only [M, srMachine, stageState]
      rw [ite_eq_left (hhalt_f a m)]
      rfl
  have hdecomp (a : α) {u : ℕ} (hu : u < prefixTime a (count a)) :
      ∃ i < count a, ∃ t ≤ τ a i, u = prefixTime a i + t := by
    have haux : ∀ m ≤ count a, u < prefixTime a m →
        ∃ i < m, ∃ t ≤ τ a i, u = prefixTime a i + t := by
      intro m
      induction m with
      | zero =>
        intro _ h
        simp [prefixTime] at h
      | succ m ih =>
        intro hm hlt
        have hpt : prefixTime a (m + 1) = prefixTime a m + (τ a m + 1) :=
          Finset.sum_range_succ _ m
        by_cases hlow : u < prefixTime a m
        · obtain ⟨i, hi, t, ht, heq⟩ := ih (by omega) hlow
          exact ⟨i, by omega, t, ht, heq⟩
        · exact ⟨m, Nat.lt_succ_self m, u - prefixTime a m, by omega, by omega⟩
    exact haux (count a) le_rfl hu
  refine ⟨hrun_prefix, fun a u hu => hdecomp a hu, fun a i hi t ht => ?_⟩
  rw [QueryMachine.runFrom_add, hrun_prefix a i hi.le, hstep_inner a hi t ht]

private theorem srMachine_output_eq {α : Type} {encA : α ↪ List Bool}
    (d : Universal.Desc) (count : α → ℕ) (f : ℕ × α → Bool) (τ : α → ℕ → ℕ)
    (hrun_f : ∀ a i t, t < τ a i →
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t).state.isNone = false)
    (hhalt_f : ∀ a i,
      ((VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) (τ a i)).state.isNone =
        true)
    (hout_f : ∀ a i,
      (VirtualWord.Native.machine d).output (delimit (encNat i) ++ encA a) (τ a i) = [f (i, a)])
    (hrun_any : ∀ a i, i < count a → ∀ t ≤ τ a i,
      (srMachine d).runFrom (encA a)
        ⟨0, count a, delimit (encNat 0),
          (VirtualWord.Native.machine d).run (delimit (encNat 0) ++ encA a) 0⟩
        ((∑ j ∈ Finset.range i, (τ a j + 1)) + t) =
        ⟨i, count a, delimit (encNat i),
          (VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t⟩)
    (a : α) :
    (srMachine d).outputFrom (encA a)
      ⟨0, count a, delimit (encNat 0),
        (VirtualWord.Native.machine d).run (delimit (encNat 0) ++ encA a) 0⟩
      (∑ j ∈ Finset.range (count a), (τ a j + 1)) =
      (List.range (count a)).map fun i => f (i, a) := by
  let M := srMachine d
  let stageState (i t : ℕ) : StreamRangeState :=
    ⟨i, count a, delimit (encNat i),
      (VirtualWord.Native.machine d).run (delimit (encNat i) ++ encA a) t⟩
  let prefixTime (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (τ a j + 1)
  have hout_stage (m : ℕ) (hm : m ≤ count a) :
      M.outputFrom (encA a) (stageState 0 0) (prefixTime m) =
        (List.range m).map fun i => f (i, a) := by
    induction m with
    | zero => simp [QueryMachine.outputFrom, QueryMachine.output, prefixTime, M, srMachine]
    | succ m ih =>
      have hpt : prefixTime (m + 1) = prefixTime m + (τ a m + 1) := Finset.sum_range_succ _ m
      have hsplit : M.outputFrom (encA a) (stageState 0 0) (prefixTime (m + 1)) =
          M.outputFrom (encA a) (stageState 0 0) (prefixTime m) ++
            ((List.range (τ a m + 1)).map fun t =>
              let s := M.runFrom (encA a) (stageState 0 0) (prefixTime m + t)
              if M.halted s then [] else M.emit (s, M.read (encA a) s)).flatten := by
        simp only [QueryMachine.outputFrom, QueryMachine.output, M, srMachine, List.append_nil,
          hpt, List.range_add, List.map_append, List.flatten_append, List.map_map]
        rfl
      rw [hsplit, ih (by omega), List.range_succ, List.map_append, List.map_singleton,
        List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      have hlast_em : (let s := M.runFrom (encA a) (stageState 0 0) (prefixTime m + τ a m);
          if M.halted s then [] else M.emit (s, M.read (encA a) s)) = [] := by
        dsimp only
        rw [hrun_any a m (by omega) (τ a m) le_rfl]
        have hnh : M.halted (stageState m (τ a m)) = false := by
          change decide (count a ≤ m) = false
          simp [Nat.not_le.mpr (by omega : m < count a)]
        rw [ite_eq_right (Bool.eq_false_iff.mp hnh)]
        dsimp only [M, srMachine, stageState]
        rw [ite_eq_left (hhalt_f a m)]
      rw [hlast_em, List.append_nil]
      have hpre_em : ((List.range (τ a m)).map fun t =>
          let s := M.runFrom (encA a) (stageState 0 0) (prefixTime m + t)
          if M.halted s then [] else M.emit (s, M.read (encA a) s)).flatten =
          (VirtualWord.Native.machine d).output (delimit (encNat m) ++ encA a) (τ a m) := by
        rw [QueryMachine.output]
        change _ = _ ++ []
        rw [List.append_nil]
        congr 1
        refine List.map_congr_left fun t ht => ?_
        have ht_lt : t < τ a m := List.mem_range.mp ht
        dsimp only
        rw [hrun_any a m (by omega) t ht_lt.le]
        have hnh : M.halted (stageState m t) = false := by
          change decide (count a ≤ m) = false
          simp [Nat.not_le.mpr (by omega : m < count a)]
        have hnr := hrun_f a m t ht_lt
        rw [ite_eq_right (Bool.eq_false_iff.mp hnh)]
        have hmh : (VirtualWord.Native.machine d).halted
            ((VirtualWord.Native.machine d).run (delimit (encNat m) ++ encA a) t) = false := hnr
        rw [ite_eq_right (Bool.eq_false_iff.mp hmh)]
        dsimp only [M, srMachine, stageState]
        rw [ite_eq_right (Bool.eq_false_iff.mp hnr)]
        change (VirtualWord.Native.machine d).emit
          ((VirtualWord.Native.machine d).run (delimit (encNat m) ++ encA a) t,
            srSymbol (stageState m t) ((encA a)[srQuery (stageState m t)]?)) = _
        rw [srSymbol_read]
        rfl
      rw [hpre_em, hout_f a m]
  exact hout_stage (count a) le_rfl

private theorem srMachine_cfg_length_le {α : Type} {encA : α ↪ List Bool}
    {k : ℕ} {Q : Type} [Fintype Q] (eS : Q ↪ ℕ) (tm : MultiTapeTM k Bool Q)
    (cf K_cnt : ℕ)
    (hsp : ∀ a i, tm.RunsInSpace (delimit (encNat i) ++ encA a)
      (cf * (Nat.log2 (delimit (encNat i) ++ encA a).length + 1))) :
    ∃ C_nat : ℕ, ∀ (a : α) (i t : ℕ),
      (encNat i).length ≤ K_cnt * (Nat.log2 (encA a).length + 1) →
      (Universal.eCfg ((VirtualWord.Native.machine (Universal.desc eS Universal.eBit tm)).run
        (delimit (encNat i) ++ encA a) t)).length ≤
        C_nat * (cf * (2 * K_cnt + 4) + 2 * K_cnt + 4) * (Nat.log2 (encA a).length + 1) := by
  obtain ⟨C_nat, hC_nat⟩ := VirtualWord.Native.budget_le eS tm
  refine ⟨C_nat, fun a i t hli => ?_⟩
  let v := delimit (encNat i) ++ encA a
  have hL1 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
  have hcfg_sp := VirtualWord.Native.length_native_run_le_of_space eS tm v t
    (cf * (Nat.log2 v.length + 1)) (hsp a i)
  have hbud := hC_nat v.length (cf * (Nat.log2 v.length + 1))
  have hlog_v : Nat.log2 v.length ≤ 2 * (encNat i).length + Nat.log2 (encA a).length + 2 := by
    simpa only [v, encProd_apply] using log2_length_encProd_le encNat encA (i, a)
  have hinner : cf * (Nat.log2 v.length + 1) + Nat.log2 v.length + 1 ≤
      (cf * (2 * K_cnt + 4) + 2 * K_cnt + 4) * (Nat.log2 (encA a).length + 1) := by
    have hlog_v' : Nat.log2 v.length + 1 ≤
        2 * (encNat i).length + (Nat.log2 (encA a).length + 1) + 2 := by omega
    generalize Nat.log2 (encA a).length + 1 = L0 at hL1 hli hlog_v' ⊢
    generalize Nat.log2 v.length = Lv at hlog_v' ⊢
    have hlv : Lv + 1 ≤ (2 * K_cnt + 4) * L0 := by nlinarith
    have hcf : cf * (Lv + 1) ≤ cf * ((2 * K_cnt + 4) * L0) := Nat.mul_le_mul_left cf hlv
    nlinarith
  exact (hcfg_sp.trans hbud).trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left C_nat hinner)

private theorem computableInLogSpace_mapRangeBool {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : ℕ × α → Bool}
    (hcount : ComputableInLogSpace count encA encNat)
    (hpoly : PolyBounded (fun a => (encA a).length) count)
    (hf : ComputableInLogSpace f (encProd encNat encA) encBool) :
    ComputableInLogSpace (fun a => (List.range (count a)).map fun i => f (i, a)) encA encBits := by
  classical
  obtain ⟨Ac, Dc, hAc⟩ := hpoly.exists_le
  obtain ⟨tf, cf, k, Q, _, tm, htm⟩ := hf
  let : Fintype Q := Fintype.ofFinite Q
  let eS : Q ↪ ℕ := (Fintype.equivFin Q).toEmbedding.trans Fin.valEmbedding
  set d := Universal.desc eS Universal.eBit tm
  set M := srMachine d
  let vinput (i : ℕ) (a : α) : List Bool := delimit (encNat i) ++ encA a
  choose τ _ hτ using fun (a : α) (i : ℕ) => exists_haltsAt_of_runsInTime (htm (i, a)).2.1
  have hrun_f (a : α) (i t : ℕ) (ht : t < τ a i) :
      ((VirtualWord.Native.machine d).run (vinput i a) t).state.isNone = false :=
    (VirtualWord.Native.halted_native eS tm _ t).trans
      (Bool.eq_false_iff.mpr (Option.isNone_iff_eq_none.not.mpr ((hτ a i).not_halted ht)))
  have hhalt_f (a : α) (i : ℕ) :
      ((VirtualWord.Native.machine d).run (vinput i a) (τ a i)).state.isNone = true :=
    (VirtualWord.Native.halted_native eS tm _ (τ a i)).trans
      (Option.isNone_iff_eq_none.mpr (hτ a i).halted)
  have hout_f (a : α) (i : ℕ) :
      (VirtualWord.Native.machine d).output (vinput i a) (τ a i) = [f (i, a)] := by
    rw [VirtualWord.Native.output_native]
    exact output_haltsAt (htm (i, a)).1 (hτ a i)
  let stageState (a : α) (i t : ℕ) : StreamRangeState :=
    ⟨i, count a, delimit (encNat i), (VirtualWord.Native.machine d).run (vinput i a) t⟩
  let prefixTime (a : α) (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, (τ a i + 1)
  obtain ⟨hrun_prefix, hdecomp, hrun_any⟩ := srMachine_run_spec d count τ hrun_f hhalt_f
  have hout_all : ∀ a, M.outputFrom (encA a) (stageState a 0 0) (prefixTime a (count a)) =
      (List.range (count a)).map fun i => f (i, a) :=
    srMachine_output_eq d count f τ hrun_f hhalt_f hout_f hrun_any
  obtain ⟨hq, hnext, hemit, hhlt, hfin⟩ := sr_parts_inSpace d
  set K_cnt := Nat.size Ac + 2 * Dc + 2
  have hcount_sp : ComputableInSpace count encA encNat
      (fun a => Nat.log2 (encA a).length + 1) :=
    (hcount.inSpace_of_length_log ⟨K_cnt, fun a => by
      have hlen := length_encNat_le_of_le_mul_pow (hAc a)
      have hL : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
      dsimp only [K_cnt]
      nlinarith⟩).mono_le (fun _ => Nat.le_succ _)
  have hstart : ComputableInSpace (fun a => stageState a 0 0) encA encStreamRangeState
      (fun a => Nat.log2 (encA a).length + 1) :=
    encStreamRangeState_mk_budget (budget_const 0) hcount_sp (budget_const (delimit []))
      (budget_const (Universal.init d))
  obtain ⟨C_nat, hcfg_nat⟩ := srMachine_cfg_length_le eS tm cf K_cnt fun a i => (htm (i, a)).2.2
  have hlen_cnt : ∀ (a : α) (i : ℕ), i ≤ count a →
      (encNat i).length ≤ K_cnt * (Nat.log2 (encA a).length + 1) := fun a i hi => by
    have h1 : (encNat i).length ≤ (encNat (count a)).length := length_encNat_mono hi
    have h2 := length_encNat_le_of_le_mul_pow (hAc a)
    dsimp only [K_cnt]
    nlinarith
  have hsize : ∃ C, ∀ (a : α) (u : ℕ), u ≤ prefixTime a (count a) →
      (encStreamRangeState (M.runFrom (encA a) (stageState a 0 0) u)).length ≤
        C * (Nat.log2 (encA a).length + 1) := by
    refine ⟨10 * K_cnt + 2 * C_nat * (cf * (2 * K_cnt + 4) + 2 * K_cnt + 4) + 20 +
        (Universal.eCfg (Universal.init d)).length, fun a u hu => ?_⟩
    have hL1 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
    rcases lt_or_eq_of_le hu with hlt | rfl
    · obtain ⟨i, hi, t, ht, rfl⟩ := hdecomp a u hlt
      rw [hrun_any a i hi t ht]
      have hli := hlen_cnt a i hi.le
      have hlc := hlen_cnt a (count a) le_rfl
      have hcfg_le := hcfg_nat a i t hli
      simp only [encStreamRangeState_apply, encStreamRangeStateFields, length_encProd,
        encBits_apply, length_delimit]
      nlinarith
    · rw [hrun_prefix a (count a) le_rfl]
      have hlc := hlen_cnt a (count a) le_rfl
      simp only [encStreamRangeState_apply, encStreamRangeStateFields, length_encProd,
        encBits_apply, length_delimit]
      have hrun0 : (VirtualWord.Native.machine d).run (vinput (count a) a) 0 = Universal.init d :=
        rfl
      rw [hrun0]
      have hinit : (Universal.eCfg (Universal.init d)).length ≤
          (Universal.eCfg (Universal.init d)).length * (Nat.log2 (encA a).length + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hnonneg : 0 ≤ 2 * C_nat * (cf * (2 * K_cnt + 4) + 2 * K_cnt + 4) *
          (Nat.log2 (encA a).length + 1) := Nat.zero_le _
      nlinarith
  obtain ⟨t_out, c_out, hres⟩ := M.computableInSpaceFrom hq hnext hemit hhlt hfin
    (fun a => prefixTime a (count a)) (fun a => Nat.log2 (encA a).length + 1) hstart
    (fun a => by rw [hrun_prefix a (count a) le_rfl]; simp [M, srMachine])
    (fun a u hu => by
      obtain ⟨i, hi, t, ht, rfl⟩ := hdecomp a u hu
      rw [hrun_any a i hi t ht]
      change decide (count a ≤ i) = false
      simp [Nat.not_le.mpr hi])
    (fun a => by rw [encBits_apply, hout_all a])
    (fun _ => le_rfl) hsize
  exact ⟨t_out, c_out, hres⟩

private theorem computableInLogSpace_natDivMod_bounded {α : Type} {encA : α ↪ List Bool}
    {N : α → ℕ} (hN : ComputableInLogSpace N encA encNat)
    (hN_poly : PolyBounded (fun a => (encA a).length) N) :
    ComputableInLogSpace
      (fun p : ℕ × α => if p.fst < N p.snd * N p.snd then (p.fst / N p.snd, p.fst % N p.snd)
        else (0, 0))
      (encProd encNat encA) (encProd encNat encNat) := by
  obtain ⟨AN, DN, hAN⟩ := hN_poly.exists_le
  have hN2_sp : ComputableInSpace (fun a => N a * N a) encA encNat
      (fun a => Nat.log2 (encA a).length + 1) := by
    have hNs : ComputableInSpace N encA encNat (fun a => Nat.log2 (encA a).length + 1) :=
      (hN.inSpace_of_length_log ⟨Nat.size AN + 2 * DN + 2, fun a => by
        have := length_encNat_le_of_le_mul_pow (hAN a)
        have h1 : 1 ≤ Nat.log2 (encA a).length + 1 := Nat.le_add_left _ _
        nlinarith⟩).mono_le (fun _ => Nat.le_succ _)
    exact budget_natMul hNs hNs
  have hN2_log : ComputableInLogSpace (fun a => N a * N a) encA encNat :=
    (hN2_sp.weaken ⟨2, fun _ => by dsimp only; omega⟩).computableInLogSpace
  have hcond : ComputableInLogSpace (fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd))
      (encProd encNat encA) encBool :=
    computableInLogSpace_natLt.comp (ComputableInLogSpace.pair
      (ComputableInLogSpace.fst encNat encA) (hN2_log.comp (ComputableInLogSpace.snd encNat encA)))
  have hN2_poly : PolyBounded (fun a => (encA a).length) (fun a => N a * N a) := by
    refine PolyBounded.of_forall_le (AN * AN) (2 * DN) fun a => ?_
    have h := hAN a
    calc N a * N a ≤ (AN * ((encA a).length + 1) ^ DN) * (AN * ((encA a).length + 1) ^ DN) :=
          Nat.mul_le_mul h h
      _ = AN * AN * ((encA a).length + 1) ^ (2 * DN) := by rw [two_mul, pow_add]; ring
  obtain ⟨A2, D2, hA2⟩ := hN2_poly.exists_le
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × α => (p.fst / N p.snd, p.fst % N p.snd)) ∘ Subtype.val)
      ((Function.Embedding.subtype fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd) = true).trans
        (encProd encNat encA))
      (encProd encNat encNat) := by
    let encSub := (Function.Embedding.subtype
      fun p : ℕ × α => decide (p.fst < N p.snd * N p.snd) = true).trans (encProd encNat encA)
    have hlog_le : ∀ x : {p : ℕ × α // decide (p.fst < N p.snd * N p.snd) = true},
        Nat.log2 (encA x.val.snd).length ≤ Nat.log2 (encSub x).length := fun x => by
      have hle : (encA x.val.snd).length ≤ (encSub x).length :=
        length_le_encProd_right encNat encA x.val
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hle
    have hk_log : ComputableInLogSpace (fun x => x.val.fst) encSub encNat :=
      (ComputableInLogSpace.fst encNat encA).restrict _
    have hN_log : ComputableInLogSpace (fun x => N x.val.snd) encSub encNat :=
      (hN.comp (ComputableInLogSpace.snd encNat encA)).restrict _
    have hk_sp : ComputableInSpace (fun x => x.val.fst) encSub encNat
        (fun x => Nat.log2 (encSub x).length) :=
      hk_log.inSpace_of_length_log ⟨Nat.size A2 + 2 * D2 + 2, fun x => by
        have hlt : x.val.fst < N x.val.snd * N x.val.snd := of_decide_eq_true x.property
        have h1 : (encNat x.val.fst).length ≤ (encNat (N x.val.snd * N x.val.snd)).length :=
          length_encNat_mono hlt.le
        have h2 := length_encNat_le_of_le_mul_pow (hA2 x.val.snd)
        have h3 := hlog_le x
        have h4 : 1 ≤ Nat.log2 (encSub x).length + 1 := Nat.le_add_left _ _
        nlinarith⟩
    have hN_sp : ComputableInSpace (fun x => N x.val.snd) encSub encNat
        (fun x => Nat.log2 (encSub x).length) :=
      hN_log.inSpace_of_length_log ⟨Nat.size AN + 2 * DN + 2, fun x => by
        have h1 := length_encNat_le_of_le_mul_pow (hAN x.val.snd)
        have h3 := hlog_le x
        have h4 : 1 ≤ Nat.log2 (encSub x).length + 1 := Nat.le_add_left _ _
        nlinarith⟩
    exact (budget_prod (budget_natDiv hk_sp hN_sp) (budget_natMod hk_sp hN_sp)).computableInLogSpace
  refine (ComputableInLogSpace.ite_subtype hcond htrue
    ((ComputableInLogSpace.const (0, 0)).restrict _)).congr_fun fun p => ?_
  by_cases h : p.fst < N p.snd * N p.snd <;> simp [h]

private theorem computableInLogSpace_natDiv2 :
    ComputableInLogSpace (fun n : ℕ => n / 2) encNat encNat :=
  ComputableInLogSpace.of_tail fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      · simp [Nat.bit0_bits m hm.ne']
    · rw [encNat_apply, encNat_apply, Nat.bit1_bits m, List.tail_cons,
        show (2 * m + 1) / 2 = m by omega]

private theorem computableInLogSpace_natMod2Eq0 :
    ComputableInLogSpace (fun n : ℕ => decide (n % 2 = 0)) encNat encBool := by
  refine ((ComputableInLogSpace.bool_not (ComputableInLogSpace.bitsHeadD false)).comp
    (ComputableInLogSpace.of_eq (f := fun n : ℕ => encNat n) fun _ => rfl)).congr_fun fun n => ?_
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · simp [Nat.bit0_bits m hm.ne']
  · simp [Nat.bit1_bits]

private theorem computableInLogSpace_rawEdgeAt {α : Type} {encA : α ↪ List Bool}
    {es : α → List RawWeightedEdge} {idx : α → ℕ}
    (hes : ComputableInLogSpace es encA encWeightedEdgeList)
    (hidx : ComputableInLogSpace idx encA encNat) :
    ComputableInLogSpace (fun a => (es a).getD (idx a) ⟨0, 0, 0⟩) encA encRawWeightedEdge := by
  have hget := (computableInLogSpace_listGetElem?_nat encRawWeightedEdge).comp
    (ComputableInLogSpace.pair hes hidx)
  exact ((ComputableInLogSpace.optionGetD (⟨0, 0, 0⟩ : RawWeightedEdge)).comp hget).congr_fun
    fun a => by simp [List.getD_eq_getElem?_getD]

private def thresholdAdjEntry (p : ℕ × WeightedGraphEdgeQuery) : Bool :=
  let ab := if p.fst < (2 * p.snd.edges.length) * (2 * p.snd.edges.length)
    then (p.fst / (2 * p.snd.edges.length), p.fst % (2 * p.snd.edges.length)) else (0, 0)
  if ab.fst = ab.snd then false
  else if rawEdgeEndpoint p.snd.edges ab.fst = rawEdgeEndpoint p.snd.edges ab.snd then true
  else if ab.fst / 2 = ab.snd / 2 then
    rawEdgeValid p.snd.numVerts (p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩) &&
      (decide ((p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩).weight <
          (p.snd.edges.getD p.snd.queryIdx ⟨0, 0, 0⟩).weight) ||
        (decide ((p.snd.edges.getD (ab.fst / 2) ⟨0, 0, 0⟩).weight =
          (p.snd.edges.getD p.snd.queryIdx ⟨0, 0, 0⟩).weight) &&
          decide (ab.fst / 2 < p.snd.queryIdx)))
  else false

private theorem computableInLogSpace_thresholdAdjEntry
    (hN_N : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encNat)
    (hN_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => 2 * q.edges.length)) :
    ComputableInLogSpace thresholdAdjEntry
      (encProd encNat encWeightedGraphEdgeQuery) encBool := by
  have hab := computableInLogSpace_natDivMod_bounded hN_N hN_poly
  have ha_f := ComputableInLogSpace.fst' hab
  have hb_f := ComputableInLogSpace.snd' hab
  have hq_snd := ComputableInLogSpace.snd encNat encWeightedGraphEdgeQuery
  have hes_p := encWeightedGraphEdgeQuery_edges_logSpace.comp hq_snd
  have hnv_p := encWeightedGraphEdgeQuery_numVerts_logSpace.comp hq_snd
  have hqi_p := encWeightedGraphEdgeQuery_queryIdx_logSpace.comp hq_snd
  have ha_div := computableInLogSpace_natDiv2.comp ha_f
  have hb_div := computableInLogSpace_natDiv2.comp hb_f
  have hea := computableInLogSpace_rawEdgeAt hes_p ha_div
  have heb := computableInLogSpace_rawEdgeAt hes_p hb_div
  have hei := computableInLogSpace_rawEdgeAt hes_p hqi_p
  have hep {idx : ℕ × WeightedGraphEdgeQuery → ℕ}
      (hidx : ComputableInLogSpace idx (encProd encNat encWeightedGraphEdgeQuery) encNat)
      (he : ComputableInLogSpace (fun p => p.snd.edges.getD (idx p / 2) ⟨0, 0, 0⟩)
        (encProd encNat encWeightedGraphEdgeQuery) encRawWeightedEdge) :
      ComputableInLogSpace (fun p => rawEdgeEndpoint p.snd.edges (idx p))
        (encProd encNat encWeightedGraphEdgeQuery) encNat :=
    (ComputableInLogSpace.ite_decide (computableInLogSpace_natMod2Eq0.comp hidx)
      (encRawWeightedEdge_u_logSpace.comp he)
      (encRawWeightedEdge_v_logSpace.comp he)).congr_fun fun _ => rfl
  have hep_a := hep ha_f hea
  have hep_b := hep hb_f heb
  have hval_a : ComputableInLogSpace
      (fun p : ℕ × WeightedGraphEdgeQuery =>
        rawEdgeValid p.snd.numVerts
          (p.snd.edges.getD
            ((if p.fst < (2 * p.snd.edges.length) * (2 * p.snd.edges.length)
              then (p.fst / (2 * p.snd.edges.length), p.fst % (2 * p.snd.edges.length))
              else (0, 0)).fst / 2) ⟨0, 0, 0⟩))
      (encProd encNat encWeightedGraphEdgeQuery) encBool := by
    have hu := encRawWeightedEdge_u_logSpace.comp hea
    have hv := encRawWeightedEdge_v_logSpace.comp hea
    have h1 := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hu hnv_p)
    have h2 := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hv hnv_p)
    have h3 := ComputableInLogSpace.bool_not (ComputableInLogSpace.equal hu hv)
    exact (ComputableInLogSpace.bool_and h1 (ComputableInLogSpace.bool_and h2 h3)).congr_fun
      fun _ => by simp [rawEdgeValid]
  have hlight_a :=
    have hwa := encRawWeightedEdge_weight_logSpace.comp hea
    have hwi := encRawWeightedEdge_weight_logSpace.comp hei
    ComputableInLogSpace.bool_or
      (computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hwa hwi))
      (ComputableInLogSpace.bool_and (ComputableInLogSpace.equal hwa hwi)
        (computableInLogSpace_natLt.comp (ComputableInLogSpace.pair ha_div hqi_p)))
  exact ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal ha_f hb_f)
    (ComputableInLogSpace.const false)
    (ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal hep_a hep_b)
      (ComputableInLogSpace.const true)
      (ComputableInLogSpace.ite_decide (ComputableInLogSpace.equal ha_div hb_div)
        (ComputableInLogSpace.bool_and hval_a hlight_a)
        (ComputableInLogSpace.const false)))

private theorem thresholdAdjEntry_eq_matrix (q : WeightedGraphEdgeQuery)
    (hi : q.queryIdx < q.edges.length) :
    let N := 2 * q.edges.length
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩).matrix =
    (List.range (N * N)).map fun k => thresholdAdjEntry (k, q) := by
  intro N
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk_lt : k < N * N := by simpa using hk
  have hN_pos : 0 < N := by omega
  have ha_lt : k / N < N := (Nat.div_lt_iff_lt_mul hN_pos).mpr hk_lt
  have hb_lt : k % N < N := Nat.mod_lt k hN_pos
  have hget_m := STCONInstance.getD_matrix
    (STCONInstance.mk N
      (fun a b : Fin N => thresholdAdj q.numVerts q.edges q.queryIdx a.val b.val)
      ⟨2 * q.queryIdx, by omega⟩ ⟨2 * q.queryIdx + 1, by omega⟩)
    ⟨k / N, ha_lt⟩ ⟨k % N, hb_lt⟩
  have hidx_eq : k / N * N + k % N = k := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod k N
  rw [List.getD_eq_getElem?_getD, hidx_eq, List.getElem?_eq_getElem hk, Option.getD_some] at hget_m
  rw [hget_m, List.getElem_map, List.getElem_range]
  dsimp only [thresholdAdj, thresholdAdjEntry]
  rw [ite_eq_left hk_lt]
  by_cases hab_eq : k / N = k % N
  · rw [ite_eq_left hab_eq, ite_eq_left hab_eq]
  · rw [ite_eq_right hab_eq, ite_eq_right hab_eq]
    by_cases hep_eq : rawEdgeEndpoint q.edges (k / N) = rawEdgeEndpoint q.edges (k % N)
    · rw [ite_eq_left hep_eq, ite_eq_left hep_eq]
    · rw [ite_eq_right hep_eq, ite_eq_right hep_eq]
      by_cases hdiv_eq : k / N / 2 = k % N / 2
      · rw [ite_eq_left hdiv_eq, ite_eq_left hdiv_eq]
        congr 1
        have hj_lt : k / N / 2 < q.edges.length := by omega
        rw [Bool.eq_iff_iff, rawEdgeLighter, decide_eq_true_iff,
          msfTieWeight_lt_iff_of_lt hj_lt hi, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      · rw [ite_eq_right hdiv_eq, ite_eq_right hdiv_eq]

private theorem computableInLogSpace_thresholdUSTCON :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      thresholdUSTCON q.numVerts q.edges q.queryIdx) encWeightedGraphEdgeQuery encUSTCON := by
  have hedges := encWeightedGraphEdgeQuery_edges_logSpace
  have hqIdx := encWeightedGraphEdgeQuery_queryIdx_logSpace
  have hmU : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => q.edges.length)
      encWeightedGraphEdgeQuery encUnary := ComputableInLogSpace.listLength.comp hedges
  have hmN := hmU.unaryToBinary_inSpace.computableInLogSpace
  have hm_le : ∀ q : WeightedGraphEdgeQuery,
      q.edges.length ≤ (encWeightedGraphEdgeQuery q).length := fun q =>
    (length_le_length_encList encRawWeightedEdge q.edges).trans
      (encWeightedGraphEdgeQuery_edges_length_le q)
  have hN_U : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hmU).congr_fun fun q => by omega
  have hN_N := hN_U.unaryToBinary_inSpace.computableInLogSpace
  have hN_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => 2 * q.edges.length) :=
    PolyBounded.of_forall_le 2 1 fun q => by
      rw [pow_one]
      have := hm_le q
      omega
  have hinBounds := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hqIdx hmN)
  have hclamp_N := ComputableInLogSpace.ite_decide hinBounds hqIdx (ComputableInLogSpace.const 0)
  have hclamp_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => if q.queryIdx < q.edges.length then q.queryIdx else 0) :=
    PolyBounded.of_forall_le 1 1 fun q => by
      rw [pow_one]
      have := hm_le q
      split_ifs <;> omega
  have hclamp_U := hclamp_N.toUnary_of_polyBounded hclamp_poly
  have hs_U : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
      encWeightedGraphEdgeQuery encUnary :=
    (ComputableInLogSpace.unaryMulConst 2 hclamp_U).congr_fun fun q => by
      dsimp only
      omega
  have ht_U := ComputableInLogSpace.unaryAdd hs_U (ComputableInLogSpace.const 1)
  have hN2_sp : ComputableInSpace
      (fun q : WeightedGraphEdgeQuery => (2 * q.edges.length) * (2 * q.edges.length))
      encWeightedGraphEdgeQuery encNat
      (fun q => Nat.log2 (encWeightedGraphEdgeQuery q).length + 1) := by
    have hNs : ComputableInSpace (fun q : WeightedGraphEdgeQuery => 2 * q.edges.length)
        encWeightedGraphEdgeQuery encNat
        (fun q => Nat.log2 (encWeightedGraphEdgeQuery q).length + 1) :=
      (hN_N.inSpace_of_length_log ⟨4, fun q => by
        have hle := hm_le q
        have hsz : (encNat (2 * q.edges.length)).length ≤
            Nat.log2 (encWeightedGraphEdgeQuery q).length + 3 := by
          rw [length_encNat_eq_size]
          have := Nat.lt_log2_self (n := (encWeightedGraphEdgeQuery q).length)
          exact Nat.size_le.mpr (by rw [pow_succ, pow_succ]; omega)
        omega⟩).mono_le (fun _ => Nat.le_succ _)
    exact budget_natMul hNs hNs
  have hN2_N := (hN2_sp.weaken ⟨2, fun _ => by dsimp only; omega⟩).computableInLogSpace
  have hN2_poly : PolyBounded (fun q => (encWeightedGraphEdgeQuery q).length)
      (fun q => (2 * q.edges.length) * (2 * q.edges.length)) :=
    PolyBounded.of_forall_le 4 2 fun q => by
      have h := hm_le q
      nlinarith
  have hmat := computableInLogSpace_mapRangeBool hN2_N hN2_poly
    (computableInLogSpace_thresholdAdjEntry hN_N hN_poly)
  have hheader : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        List.replicate (2 * q.edges.length) true ++
          false :: (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0))
            true ++ false ::
            (List.replicate (2 * (if q.queryIdx < q.edges.length then q.queryIdx else 0) + 1) true
              ++ [false])))
      encWeightedGraphEdgeQuery encBits := by
    have h1 := ComputableInLogSpace.of_eq (f := fun n : ℕ => List.replicate n true)
      (encIn := encUnary) (encMid := encBits) fun _ => rfl
    have hfal := ComputableInLogSpace.const (encIn := encWeightedGraphEdgeQuery)
      (encMid := encBits) [false]
    exact (ComputableInLogSpace.bitsAppend (h1.comp hN_U)
      (ComputableInLogSpace.bitsAppend hfal
        (ComputableInLogSpace.bitsAppend (h1.comp hs_U)
          (ComputableInLogSpace.bitsAppend hfal
            (ComputableInLogSpace.bitsAppend (h1.comp ht_U) hfal))))).congr_fun fun _ => by simp
  have hfull := ComputableInLogSpace.ite_decide hinBounds
    (ComputableInLogSpace.bitsAppend hheader hmat)
    (ComputableInLogSpace.const (encUSTCON USTCONInstance.edgeTwo))
  refine hfull.congr fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · rw [ite_eq_left hi, ite_eq_left hi]
    dsimp only [encUSTCON, Function.Embedding.coeFn_mk, USTCONInstance.encode,
      USTCONInstance.toSTCONInstance, STCONInstance.encode, thresholdUSTCON]
    rw [dite_eq_left hi]
    simp only [encBits_apply, List.append_assoc, List.cons_append, List.nil_append,
      thresholdAdjEntry_eq_matrix q hi]
  · rw [ite_eq_right hi]
    dsimp only [thresholdUSTCON]
    rw [dite_eq_right hi]
    rfl

private theorem computableInLogSpace_canonicalMSFEdgeSelected :
    ComputableInLogSpace (fun q : WeightedGraphEdgeQuery =>
      canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx)
      encWeightedGraphEdgeQuery encBool := by
  classical
  have hnumV := encWeightedGraphEdgeQuery_numVerts_logSpace
  have hedges := encWeightedGraphEdgeQuery_edges_logSpace
  have hqIdx := encWeightedGraphEdgeQuery_queryIdx_logSpace
  have hmN : ComputableInLogSpace (fun q : WeightedGraphEdgeQuery => q.edges.length)
      encWeightedGraphEdgeQuery encNat :=
    (ComputableInLogSpace.listLength.comp hedges).unaryToBinary_inSpace.computableInLogSpace
  have hinB := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hqIdx hmN)
  have heq := computableInLogSpace_rawEdgeAt hedges hqIdx
  have hval : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        rawEdgeValid q.numVerts (q.edges.getD q.queryIdx ⟨0, 0, 0⟩))
      encWeightedGraphEdgeQuery encBool := by
    have hu := encRawWeightedEdge_u_logSpace.comp heq
    have hv := encRawWeightedEdge_v_logSpace.comp heq
    have h1 := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hu hnumV)
    have h2 := computableInLogSpace_natLt.comp (ComputableInLogSpace.pair hv hnumV)
    have h3 := ComputableInLogSpace.bool_not (ComputableInLogSpace.equal hu hv)
    refine (ComputableInLogSpace.bool_and h1 (ComputableInLogSpace.bool_and h2 h3)).congr_fun
      fun _ => by simp [rawEdgeValid]
  have hust : ComputableInLogSpace
      (fun q : WeightedGraphEdgeQuery =>
        !(decide (thresholdUSTCON q.numVerts q.edges q.queryIdx ∈ USTCON)))
      encWeightedGraphEdgeQuery encBool :=
    ComputableInLogSpace.bool_not
      (Cslib.USTCON.computableInLogSpace_decide.comp computableInLogSpace_thresholdUSTCON)
  refine (ComputableInLogSpace.bool_and hinB (ComputableInLogSpace.bool_and hval hust)).congr_fun
    fun q => ?_
  by_cases hi : q.queryIdx < q.edges.length
  · dsimp only [canonicalMSFEdgeSelected, Function.comp_apply]
    rw [dite_eq_left hi, decide_eq_true hi, Bool.true_and]
    have hgetD : q.edges.getD q.queryIdx ⟨0, 0, 0⟩ = q.edges[q.queryIdx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [hgetD]
    congr 1; congr 1
    rw [Bool.eq_iff_iff, rel_edgePartition_iff_reachable, toSimpleGraph_graphEdges]
    exact (decide_eq_true_iff).symm
  · dsimp only [canonicalMSFEdgeSelected, Function.comp_apply]
    rw [dite_eq_right hi, decide_eq_false hi, Bool.false_and]

private def keepTrueT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), if b then [true] else [])
  final _ := []
  length_step_le _ b := by cases b <;> simp
  length_final_le _ := by simp

private theorem run_keepTrueT (l : List Bool) :
    keepTrueT.run () l = List.replicate (l.count true) true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Transducer.run_cons]
    cases b
    · change [] ++ keepTrueT.run () l = _
      simp [ih]
    · change [true] ++ keepTrueT.run () l = _
      simp [ih, List.replicate_succ]

private theorem computableInLogSpace_bitsCountTrue :
    ComputableInLogSpace (fun l : List Bool => l.count true) encBits encNat :=
  (keepTrueT.computableInLogSpace (encIn := encBits) (encOut := encUnary) fun l => by
    change List.replicate (l.count true) true = keepTrueT.run () l
    exact (run_keepTrueT l).symm).unaryToBinary_inSpace.computableInLogSpace

private theorem list_count_true_map {α : Type*} (l : List α) (f : α → Bool) :
    (l.map f).count true = (l.map fun x => if f x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih, Nat.add_comm]

private def msfColSum (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) : ℕ :=
  ((List.range edges.length).map fun i =>
    if canonicalMSFEdgeSelected numVerts edges i &&
        (edges.getD i ⟨0, 0, 0⟩).weight.testBit k then 1 else 0).sum

private theorem msfColSum_le_length (numVerts : ℕ) (edges : List RawWeightedEdge) (k : ℕ) :
    msfColSum numVerts edges k ≤ edges.length := by
  unfold msfColSum
  have hle : ∀ l : List ℕ, (l.map fun i =>
      if canonicalMSFEdgeSelected numVerts edges i &&
          (edges.getD i ⟨0, 0, 0⟩).weight.testBit k then 1 else 0).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      split_ifs <;> omega
  simpa only [List.length_range] using hle (List.range edges.length)

private theorem computableInLogSpace_msfColSum :
    ComputableInLogSpace
      (fun p : ℕ × WeightedGraphWeightBound => msfColSum p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedGraphWeightBound) encNat := by
  let encIn := encProd encNat encWeightedGraphWeightBound
  have hinst := ComputableInLogSpace.snd encNat encWeightedGraphWeightBound
  have hedges := encWeightedGraphWeightBound_edges_logSpace.comp hinst
  have hmN : ComputableInLogSpace (fun p : ℕ × WeightedGraphWeightBound => p.snd.edges.length)
      encIn encNat :=
    (ComputableInLogSpace.listLength.comp hedges).unaryToBinary_inSpace.computableInLogSpace
  have hm_poly : PolyBounded (fun p : ℕ × WeightedGraphWeightBound => (encIn p).length)
      (fun p : ℕ × WeightedGraphWeightBound => p.snd.edges.length) :=
    PolyBounded.of_forall_le 1 1 fun p => by
      rw [pow_one]
      have h1 : p.snd.edges.length ≤ (encWeightedEdgeList p.snd.edges).length :=
        length_le_length_encList encRawWeightedEdge p.snd.edges
      have h2 := encWeightedGraphWeightBound_edges_length_le p.snd
      have h3 : (encWeightedGraphWeightBound p.snd).length ≤ (encIn p).length :=
        length_le_encProd_right encNat encWeightedGraphWeightBound p
      omega
  have hi := ComputableInLogSpace.fst encNat encIn
  have hp := ComputableInLogSpace.snd encNat encIn
  have hk := (ComputableInLogSpace.fst encNat encWeightedGraphWeightBound).comp hp
  have hinst' := (ComputableInLogSpace.snd encNat encWeightedGraphWeightBound).comp hp
  have hnv := encWeightedGraphWeightBound_numVerts_logSpace.comp hinst'
  have hes := encWeightedGraphWeightBound_edges_logSpace.comp hinst'
  have htoQ : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        WeightedGraphEdgeQuery.mk q.snd.snd.numVerts q.snd.snd.edges q.fst)
      (encProd encNat encIn) encWeightedGraphEdgeQuery :=
    (ComputableInLogSpace.pair hnv (ComputableInLogSpace.pair hes hi)).congr fun _ => rfl
  have hsel : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        canonicalMSFEdgeSelected q.snd.snd.numVerts q.snd.snd.edges q.fst)
      (encProd encNat encIn) encBool :=
    computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ
  have hw := encRawWeightedEdge_weight_logSpace.comp (computableInLogSpace_rawEdgeAt hes hi)
  have hbit : ComputableInLogSpace
      (fun q : ℕ × (ℕ × WeightedGraphWeightBound) =>
        (q.snd.snd.edges.getD q.fst ⟨0, 0, 0⟩).weight.testBit q.snd.fst)
      (encProd encNat encIn) encBool := by
    have hget := computableInLogSpace_bitsGetElem?.comp
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.of_eq (f := fun n : ℕ => encNat n) fun _ => rfl).comp hw) hk)
    exact ((ComputableInLogSpace.optionGetD false).comp hget).congr_fun fun q =>
      (bits_getElem?_getD_eq_testBit _ _).symm
  have hbits := computableInLogSpace_mapRangeBool hmN hm_poly
    (ComputableInLogSpace.bool_and hsel hbit)
  exact (computableInLogSpace_bitsCountTrue.comp hbits).congr_fun fun p => by
    simp only [Function.comp_apply, msfColSum]
    exact (list_count_true_map _ _).symm

private theorem list_sum_mod_two_pow (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ k)).sum % 2 ^ k = l.sum % 2 ^ k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

private theorem list_sum_mod_two_pow_succ (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ (k + 1))).sum =
      (l.map (· % 2 ^ k)).sum + 2 ^ k * (l.map fun x => if x.testBit k then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ih, mod_two_pow_succ_eq]
    cases a.testBit k <;> simp <;> ring

private theorem list_sum_mod_two_pow_div_le (l : List ℕ) (k : ℕ) :
    (l.map (· % 2 ^ k)).sum / 2 ^ k ≤ l.length := by
  have hsum : (l.map (· % 2 ^ k)).sum ≤ l.length * 2 ^ k := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hlt : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
      rw [Nat.succ_mul]
      omega
  exact Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hsum)

private theorem list_sum_carry_and_bit (l : List ℕ) (k : ℕ) :
    let c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
    let col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
    (l.map (· % 2 ^ (k + 1))).sum / 2 ^ (k + 1) = (c + col) / 2 ∧
      l.sum.testBit k = decide (1 ≤ (c + col) % 2) := by
  dsimp only
  set c : ℕ := (l.map (· % 2 ^ k)).sum / 2 ^ k
  set col : ℕ := (l.map fun x => if x.testBit k then (1 : ℕ) else 0).sum
  have hdiv : 2 ^ k * c + l.sum % 2 ^ k = (l.map (· % 2 ^ k)).sum := by
    rw [← list_sum_mod_two_pow l k]
    exact Nat.div_add_mod _ _
  have hq : 2 * ((c + col) / 2) + (c + col) % 2 = c + col := Nat.div_add_mod _ _
  have hr : (c + col) % 2 < 2 := Nat.mod_lt _ two_pos
  have hrem : l.sum % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlt : l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) < 2 ^ (k + 1) := by
    have hr1 : (c + col) % 2 ≤ 1 := by omega
    have hm : 2 ^ k * ((c + col) % 2) ≤ 2 ^ k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ k) hr1
    rw [pow_succ]; omega
  have hsucc : (l.map (· % 2 ^ (k + 1))).sum =
      2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
    calc (l.map (· % 2 ^ (k + 1))).sum
        = (l.map (· % 2 ^ k)).sum + 2 ^ k * col := list_sum_mod_two_pow_succ l k
      _ = 2 ^ k * (c + col) + l.sum % 2 ^ k := by rw [← hdiv]; ring
      _ = 2 ^ k * (2 * ((c + col) / 2) + (c + col) % 2) + l.sum % 2 ^ k := by rw [hq]
      _ = 2 ^ (k + 1) * ((c + col) / 2) + (l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2)) := by
          rw [pow_succ]; ring
  constructor
  · rw [hsucc, Nat.mul_add_div (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hlt, add_zero]
  · have hmod : l.sum % 2 ^ (k + 1) = l.sum % 2 ^ k + 2 ^ k * ((c + col) % 2) := by
      rw [← list_sum_mod_two_pow l (k + 1), hsucc, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [mod_two_pow_succ_eq] at hmod
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    cases hb : l.sum.testBit k <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod
    · have : (c + col) % 2 = 0 := by nlinarith
      simp [this]
    · have : (c + col) % 2 = 1 := by nlinarith
      simp [this]

private def msfWeightLeStep (p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound) :
    Option ((ℕ × ℕ) × Bool) :=
  let (((k, carry), le), inst) := p
  let limit := 2 * (encWeightedGraphWeightBound inst).length + 1
  if limit ≤ k then none
  else
    let col := msfColSum inst.numVerts inst.edges k
    let tot := carry + col
    let sBit := decide (1 ≤ tot % 2)
    let bBit := (encNat inst.weightBound)[k]?.getD false
    some ((k + 1, tot / 2), if sBit != bBit then bBit else le)

private abbrev encMSFReg : ((ℕ × ℕ) × Bool) ↪ List Bool :=
  encProd (encProd encNat encNat) encBool

private theorem msfWeightLeStep_inSpace :
    ComputableInSpace msfWeightLeStep
      (encProd encMSFReg encWeightedGraphWeightBound) (encOption encMSFReg)
      (fun p => (encMSFReg p.fst).length +
        Nat.log2 (encWeightedGraphWeightBound p.snd).length) := by
  have hcov : CoversContext encMSFReg encWeightedGraphWeightBound
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    .refl _
  have hreg := budget_registers hcov
  have hkc := fst' hreg
  have hk := fst' hkc
  have hcarry := snd' hkc
  have hle := snd' hreg
  have hlen_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encWeightedGraphWeightBound p.snd).length)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat :=
    (computableInLogSpace_bitsLength.comp
      ((ComputableInLogSpace.of_eq (f := fun inst : WeightedGraphWeightBound =>
          encWeightedGraphWeightBound inst) fun _ => rfl).comp
        (ComputableInLogSpace.snd encMSFReg encWeightedGraphWeightBound))).congr_fun fun _ => rfl
  have hL : ComputableInSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encWeightedGraphWeightBound p.snd).length)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    hlen_log.inSpace_context ⟨2, fun p => by
      dsimp only
      have hnat := length_encNat_le_log2 (le_refl (encWeightedGraphWeightBound p.snd).length)
      omega⟩
  have hlim := budget_natAdd (budget_natMul (budget_const 2) hL) (budget_const 1)
  have hstop := budget_natLe hlim hk
  have hpair_k : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound => (p.fst.fst.fst, p.snd))
      (encProd encMSFReg encWeightedGraphWeightBound)
      (encProd encNat encWeightedGraphWeightBound) :=
    ComputableInLogSpace.pair
      ((ComputableInLogSpace.fst encNat encNat).comp
        ((ComputableInLogSpace.fst (encProd encNat encNat) encBool).comp
          (ComputableInLogSpace.fst encMSFReg encWeightedGraphWeightBound)))
      (ComputableInLogSpace.snd encMSFReg encWeightedGraphWeightBound)
  have hcol_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        msfColSum p.snd.numVerts p.snd.edges p.fst.fst.fst)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat :=
    (computableInLogSpace_msfColSum.comp hpair_k).congr_fun fun _ => rfl
  have hcol : ComputableInSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        msfColSum p.snd.numVerts p.snd.edges p.fst.fst.fst)
      (encProd encMSFReg encWeightedGraphWeightBound) encNat
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    hcol_log.inSpace_context ⟨2, fun p => by
      dsimp only
      have h1 := msfColSum_le_length p.snd.numVerts p.snd.edges p.fst.fst.fst
      have h2 : p.snd.edges.length ≤ (encWeightedEdgeList p.snd.edges).length :=
        length_le_length_encList encRawWeightedEdge p.snd.edges
      have h3 := encWeightedGraphWeightBound_edges_length_le p.snd
      have hnat := length_encNat_le_log2 (h1.trans (h2.trans h3))
      omega⟩
  have htot := budget_natAdd hcarry hcol
  have hsBit := budget_natLe (budget_const 1) (budget_natMod htot (budget_const 2))
  have hwb_log : ComputableInLogSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encNat p.snd.weightBound, p.fst.fst.fst))
      (encProd encMSFReg encWeightedGraphWeightBound) (encProd encBits encNat) :=
    (ComputableInLogSpace.pair
      ((ComputableInLogSpace.of_eq (f := fun n : ℕ => encNat n) fun _ => rfl).comp
        (encWeightedGraphWeightBound_weightBound_logSpace.comp
          (ComputableInLogSpace.snd encMSFReg encWeightedGraphWeightBound)))
      ((ComputableInLogSpace.fst encNat encNat).comp
        ((ComputableInLogSpace.fst (encProd encNat encNat) encBool).comp
          (ComputableInLogSpace.fst encMSFReg encWeightedGraphWeightBound)))).congr_fun fun _ => rfl
  have hbOpt : ComputableInSpace
      (fun p : ((ℕ × ℕ) × Bool) × WeightedGraphWeightBound =>
        (encNat p.snd.weightBound)[p.fst.fst.fst]?)
      (encProd encMSFReg encWeightedGraphWeightBound) (encOption encBool)
      (fun p => (encMSFReg p.fst).length + Nat.log2 (encWeightedGraphWeightBound p.snd).length) :=
    ((computableInLogSpace_bitsGetElem?.comp hwb_log).congr_fun fun _ => rfl).inSpace_context
      ⟨2, fun p => by
        dsimp only
        have ho := length_encOption_encBool_le ((encNat p.snd.weightBound)[p.fst.fst.fst]?)
        dsimp only [encMSFReg]
        rw [length_encProd (enc₁ := encProd encNat encNat) (enc₂ := encBool)]
        simp only [Function.comp_apply, encBool_apply, List.length_singleton]
        omega⟩
  have hbBit := budget_finite (encC := encBool) (fun o : Option Bool => o.getD false) hbOpt
  have hnextLe := budget_ite
    (budget_finite (encC := encBool) (fun q : Bool × Bool => q.fst != q.snd)
      (budget_prod hsBit hbBit)) hbBit hle
  have hnext := budget_optionSome
    (budget_prod (budget_prod (budget_natSucc hk) (budget_natDiv htot (budget_const 2))) hnextLe)
  exact (budget_ite hstop (budget_const none) hnext).of_enc_eq fun _ => by
    congr 1
    simp only [decide_eq_true_eq]
    rfl

private theorem msfWeightList_sum_lt (inst : WeightedGraphWeightBound) :
    let wList := (List.range inst.edges.length).map fun i =>
      if canonicalMSFEdgeSelected inst.numVerts inst.edges i then
        (inst.edges.getD i ⟨0, 0, 0⟩).weight
      else 0
    let steps := 2 * (encWeightedGraphWeightBound inst).length + 1
    wList.sum < 2 ^ steps ∧ inst.weightBound < 2 ^ steps := by
  intro wList steps
  set L0 := (encWeightedGraphWeightBound inst).length
  have hwb_lt : inst.weightBound < 2 ^ steps := by
    have hlen := encWeightedGraphWeightBound_weightBound_length_le inst
    have h1 : inst.weightBound < 2 ^ inst.weightBound.size := Nat.lt_size_self _
    rw [← length_encNat_eq_size] at h1
    exact h1.trans_le (Nat.pow_le_pow_right two_pos (by dsimp only [steps]; omega))
  refine ⟨?_, hwb_lt⟩
  have hbound : ∀ x ∈ wList, x < 2 ^ L0 := by
    intro x hx
    simp only [wList, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    split_ifs
    · have hgetD : inst.edges.getD i ⟨0, 0, 0⟩ = inst.edges[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hgetD]
      set e := inst.edges[i]
      have h1 : (encNat e.weight).length ≤ (encRawWeightedEdge e).length :=
        encRawWeightedEdge_weight_length_le e
      have h2 : (encRawWeightedEdge e).length ≤ (encWeightedEdgeList inst.edges).length :=
        length_le_encList_of_mem encRawWeightedEdge (List.getElem_mem hi)
      have h3 : (encWeightedEdgeList inst.edges).length ≤ L0 :=
        encWeightedGraphWeightBound_edges_length_le inst
      have hlt := Nat.lt_size_self e.weight
      rw [← length_encNat_eq_size] at hlt
      exact hlt.trans_le (Nat.pow_le_pow_right two_pos (h1.trans (h2.trans h3)))
    · exact Nat.two_pow_pos L0
  have hsum_le : wList.sum ≤ wList.length * 2 ^ L0 := by
    have haux : ∀ l : List ℕ, (∀ x ∈ l, x < 2 ^ L0) → l.sum ≤ l.length * 2 ^ L0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.sum_cons, List.length_cons]
        have ha := hl a (List.mem_cons_self ..)
        have htail := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        rw [Nat.succ_mul]
        omega
    exact haux wList hbound
  have hlen_le : wList.length ≤ L0 := by
    have h1 : wList.length = inst.edges.length := by simp [wList]
    have h2 : inst.edges.length ≤ (encWeightedEdgeList inst.edges).length :=
      length_le_length_encList encRawWeightedEdge inst.edges
    have h3 : (encWeightedEdgeList inst.edges).length ≤ L0 :=
      encWeightedGraphWeightBound_edges_length_le inst
    omega
  calc wList.sum ≤ wList.length * 2 ^ L0 := hsum_le
    _ ≤ L0 * 2 ^ L0 := Nat.mul_le_mul_right _ hlen_le
    _ < 2 ^ L0 * 2 ^ L0 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos L0)
    _ = 2 ^ (2 * L0) := by rw [← pow_add, two_mul]
    _ < 2 ^ (2 * L0 + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos (2 * L0)
        omega

private theorem computableInLogSpace_msfWeightLe :
    ComputableInLogSpace
      (fun inst : WeightedGraphWeightBound =>
        decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound))
      encWeightedGraphWeightBound encBool := by
  let wList (inst : WeightedGraphWeightBound) : List ℕ :=
    (List.range inst.edges.length).map fun i =>
      if canonicalMSFEdgeSelected inst.numVerts inst.edges i then
        (inst.edges.getD i ⟨0, 0, 0⟩).weight
      else 0
  let traj (inst : WeightedGraphWeightBound) (j : ℕ) : (ℕ × ℕ) × Bool :=
    ((j, ((wList inst).map (· % 2 ^ j)).sum / 2 ^ j),
      decide ((wList inst).sum % 2 ^ j ≤ inst.weightBound % 2 ^ j))
  let steps (inst : WeightedGraphWeightBound) : ℕ :=
    2 * (encWeightedGraphWeightBound inst).length + 1
  have hcol_eq (inst : WeightedGraphWeightBound) (j : ℕ) :
      ((wList inst).map fun x => if x.testBit j then 1 else 0).sum =
        msfColSum inst.numVerts inst.edges j := by
    simp only [wList, List.map_map, msfColSum]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    cases canonicalMSFEdgeSelected inst.numVerts inst.edges i <;> simp
  have hloop := ComputableInSpace.loopWith (encA := encWeightedGraphWeightBound)
    (encR := encMSFReg)
    (step := msfWeightLeStep) (init := fun _ => ((0, 0), true))
    (S := fun _ => 0)
    (B := fun inst => 8 * (Nat.log2 (encWeightedGraphWeightBound inst).length + 4))
    traj steps (budget_const ((0, 0), true)) msfWeightLeStep_inSpace
    (fun inst => by simp [traj, Nat.mod_one])
    (fun inst j hj => by
      dsimp only [msfWeightLeStep, traj]
      have hnot : ¬ (2 * (encWeightedGraphWeightBound inst).length + 1 ≤ j) := by
        dsimp only [steps] at hj
        omega
      simp only [hnot, ↓reduceIte]
      have hcb := list_sum_carry_and_bit (wList inst) j
      dsimp only at hcb
      rw [hcol_eq inst j] at hcb
      rw [hcb.1, ← hcb.2]
      congr 1
      congr 1
      rw [encNat_apply, bits_getElem?_getD_eq_testBit,
        mod_two_pow_succ_eq (wList inst).sum j, mod_two_pow_succ_eq inst.weightBound j]
      have h1 : (wList inst).sum % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      have h2 : inst.weightBound % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
      cases (wList inst).sum.testBit j <;> cases inst.weightBound.testBit j
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, add_zero]
        exact (decide_eq_true (by omega)).symm
      · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true,
          ↓reduceIte, add_zero]
        exact (decide_eq_false (by omega)).symm
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        exact Nat.add_le_add_iff_right.symm)
    (fun inst => by simp [msfWeightLeStep, traj, steps])
    (fun inst j hj => by
      have hj_le : j ≤ 2 * (encWeightedGraphWeightBound inst).length + 1 := hj
      have hsz_j : (encNat j).length ≤ Nat.log2 (encWeightedGraphWeightBound inst).length + 3 := by
        rw [length_encNat_eq_size]
        have hlt := Nat.lt_log2_self (n := (encWeightedGraphWeightBound inst).length)
        exact Nat.size_le.mpr (by rw [pow_succ, pow_succ, pow_succ]; omega)
      have hc_le : ((wList inst).map (· % 2 ^ j)).sum / 2 ^ j ≤
          (encWeightedGraphWeightBound inst).length := by
        have h1 := list_sum_mod_two_pow_div_le (wList inst) j
        have hlen : (wList inst).length = inst.edges.length := by simp [wList]
        have h2 : inst.edges.length ≤ (encWeightedEdgeList inst.edges).length :=
          length_le_length_encList encRawWeightedEdge inst.edges
        have h3 := encWeightedGraphWeightBound_edges_length_le inst
        omega
      have hsz_c := length_encNat_le_log2 hc_le
      dsimp only [traj, encMSFReg]
      rw [length_encProd (enc₁ := encProd encNat encNat) (enc₂ := encBool),
        length_encProd (enc₁ := encNat) (enc₂ := encNat)]
      simp only [encBool_apply, List.length_singleton]
      omega)
  have hres : ComputableInSpace (fun inst => (traj inst (steps inst)).snd)
      encWeightedGraphWeightBound encBool
      (fun inst => Nat.log2 (encWeightedGraphWeightBound inst).length) :=
    (snd' hloop).weaken ⟨40, fun inst => by dsimp only; omega⟩
  refine hres.computableInLogSpace.congr_fun fun inst => ?_
  dsimp only [traj]
  obtain ⟨hsum_lt, hwb_lt⟩ := msfWeightList_sum_lt inst
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hwb_lt]
  rfl

private theorem image_mem_L_of_range_mem_L {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ L enc) (hrange : Set.range enc ∈ L encBits) :
    (enc '' A : Set (List Bool)) ∈ L encBits := by
  classical
  obtain ⟨f, hf, hAf⟩ := hA
  obtain ⟨v, hv, hrv⟩ := hrange
  let dec (x : {w : List Bool // v w = true}) : α := Classical.choose ((hrv x.val).mpr x.property)
  have hdec (x : {w : List Bool // v w = true}) : enc (dec x) = x.val :=
    Classical.choose_spec ((hrv x.val).mpr x.property)
  let F (w : List Bool) : Bool :=
    if h : v w = true then f (dec ⟨w, h⟩) else false
  have htrue : ComputableInLogSpace (F ∘ Subtype.val)
      ((Function.Embedding.subtype (v · = true)).trans encBits) encBool := by
    obtain ⟨t, c, k, S, hS, tm, htm⟩ := hf
    refine ⟨fun x => t (dec x), c, k, S, hS, tm, fun x => ?_⟩
    have hF : (F ∘ Subtype.val) x = f (dec x) := by
      change (if h : v x.val = true then f (dec ⟨x.val, h⟩) else false) = f (dec x)
      rw [dite_eq_left x.property]
    have henc : ((Function.Embedding.subtype (v · = true)).trans encBits) x = enc (dec x) :=
      (hdec x).symm
    dsimp only
    rw [hF, henc]
    exact htm (dec x)
  have hfalse : ComputableInLogSpace (F ∘ Subtype.val)
      ((Function.Embedding.subtype (v · = false)).trans encBits) encBool :=
    ((ComputableInLogSpace.const false).restrict _).congr_fun fun x => by
      change (if h : v x.val = true then f (dec ⟨x.val, h⟩) else false) = false
      have hne : v x.val ≠ true := by rw [x.property]; exact Bool.false_ne_true
      rw [dite_eq_right hne]
  have hF_log : ComputableInLogSpace F encBits encBool :=
    (ComputableInLogSpace.ite_subtype hv htrue hfalse).congr_fun fun w => by
      by_cases hw : v w = true <;> simp [F, hw]
  refine ⟨F, hF_log, fun w => ?_⟩
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hv_a : v (enc a) = true := (hrv (enc a)).mp ⟨a, rfl⟩
    dsimp only [F]
    rw [dite_eq_left hv_a]
    have hda : dec ⟨enc a, hv_a⟩ = a := enc.injective (hdec ⟨enc a, hv_a⟩)
    rw [hda]
    exact (hAf a).mp ha
  · intro hFw
    by_cases hv_w : v w = true
    · dsimp only [F] at hFw
      rw [dite_eq_left hv_w] at hFw
      exact ⟨dec ⟨w, hv_w⟩, (hAf _).mpr hFw, hdec ⟨w, hv_w⟩⟩
    · dsimp only [F] at hFw
      rw [dite_eq_right hv_w] at hFw
      cases hFw

private def validNatBits (w : List Bool) : Bool := w.foldl (fun _ b => b) true

private theorem validNatBits_cons_of_ne_nil (b : Bool) {w : List Bool} (hw : w ≠ []) :
    validNatBits (b :: w) = validNatBits w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons c u => simp [validNatBits]

private theorem validNatBits_eq_true_iff (w : List Bool) :
    validNatBits w = true ↔ w ∈ Set.range encNat := by
  constructor
  · intro hw
    induction w with
    | nil => exact ⟨0, rfl⟩
    | cons b rest ih =>
      cases rest with
      | nil =>
        have hb : b = true := by simpa [validNatBits] using hw
        subst hb; exact ⟨1, rfl⟩
      | cons c u =>
        have hrest : validNatBits (c :: u) = true := by
          simpa [validNatBits_cons_of_ne_nil b (List.cons_ne_nil c u)] using hw
        obtain ⟨m, hm⟩ := ih hrest
        have hm0 : m ≠ 0 := by
          rintro rfl; simp [encNat_apply] at hm
        refine ⟨Nat.bit b m, ?_⟩
        rw [encNat_apply, Nat.bits_append_bit m b (fun h0 => absurd h0 hm0)]
        simpa [encNat_apply] using hm
  · rintro ⟨n, rfl⟩
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b m h ih =>
      rw [encNat_apply, Nat.bits_append_bit m b h]
      by_cases hm : m = 0
      · subst hm
        have hb : b = true := h rfl
        subst hb; rfl
      · have hne : m.bits ≠ [] := by
          intro he
          have : m = 0 := encNat.injective (by simpa [encNat_apply] using he)
          exact hm this
        rw [validNatBits_cons_of_ne_nil b hne]
        exact ih

private theorem range_encNat_mem_L : Set.range encNat ∈ L encBits :=
  ⟨validNatBits, ComputableInLogSpace.bitsFoldl (fun _ b => b) true,
    fun w => (validNatBits_eq_true_iff w).symm⟩

private def hasFrameStep (q : Fin 3) (b : Bool) : Fin 3 :=
  match q.val with
  | 0 => if b then 1 else 2
  | 1 => 0
  | _ => 2

private def hasFrame (w : List Bool) : Bool := decide (w.foldl hasFrameStep 0 = 2)

private theorem foldl_hasFrameStep_two (w : List Bool) : w.foldl hasFrameStep 2 = 2 := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem hasFrame_eq_true_iff (w : List Bool) :
    hasFrame w = true ↔ w = delimit (undelimit w) ++ dropDelimited w := by
  suffices h : ∀ n (w : List Bool), w.length ≤ n →
      (w.foldl hasFrameStep 0 = 2 ↔ w = delimit (undelimit w) ++ dropDelimited w) by
    simpa [hasFrame] using h w.length w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    cases w with
    | nil => simp [MultiTapeTM.delimit, undelimit, dropDelimited]
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w hw
    match w with
    | [] => simp [MultiTapeTM.delimit, undelimit, dropDelimited]
    | false :: v =>
      simp only [List.foldl_cons, hasFrameStep, Fin.val_zero, Bool.false_eq_true, ↓reduceIte,
        foldl_hasFrameStep_two, undelimit, dropDelimited, delimit_nil, List.singleton_append]
    | [true] =>
      simp [hasFrameStep, MultiTapeTM.delimit, undelimit, dropDelimited]
    | true :: b :: v =>
      have hv : v.length ≤ n := by simp at hw; omega
      have hstep : (true :: b :: v).foldl hasFrameStep 0 = v.foldl hasFrameStep 0 := rfl
      rw [hstep, ih v hv]
      simp [undelimit, dropDelimited, delimit_cons]

private theorem computableInLogSpace_hasFrame :
    ComputableInLogSpace hasFrame encBits encBool :=
  ComputableInLogSpace.of_foldl_bool (0 : Fin 3) hasFrameStep (fun q => decide (q = 2))
    fun _ => rfl

private theorem range_encProd_mem_L {α β : Type} {e₁ : α ↪ List Bool} {e₂ : β ↪ List Bool}
    (h₁ : Set.range e₁ ∈ L encBits) (h₂ : Set.range e₂ ∈ L encBits) :
    Set.range (encProd e₁ e₂) ∈ L encBits := by
  obtain ⟨v₁, hv₁, hrv₁⟩ := h₁
  obtain ⟨v₂, hv₂, hrv₂⟩ := h₂
  have hdrop : ComputableInLogSpace dropDelimited encBits encBits :=
    ComputableInLogSpace.of_dropDelimited fun _ => rfl
  refine ⟨fun w => hasFrame w && v₁ (undelimit w) && v₂ (dropDelimited w),
    ComputableInLogSpace.bool_and
      (ComputableInLogSpace.bool_and computableInLogSpace_hasFrame
        (hv₁.comp ComputableInLogSpace.undelimit))
      (hv₂.comp hdrop), fun w => ?_⟩
  simp only [Bool.and_eq_true, hasFrame_eq_true_iff, ← hrv₁, ← hrv₂]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨⟨by simp, ⟨a, by simp⟩⟩, ⟨b, by simp⟩⟩
  · rintro ⟨⟨hfr, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), by rw [encProd_apply, ha, hb, ← hfr]⟩

private def framedListStep (q : Fin 3) (b : Bool) : Fin 3 :=
  match q.val with
  | 0 => if b then 1 else 0
  | 1 => 2
  | _ => if b then 1 else 0

private def isFramedList (w : List Bool) : Bool := decide (w.foldl framedListStep 0 = 0)

private theorem foldl_framedListStep_two_eq_zero {w : List Bool} (hw : w ≠ []) :
    w.foldl framedListStep 2 = w.foldl framedListStep 0 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> rfl

private theorem foldl_framedListStep_frame_append (u v : List Bool) :
    (delimit u ++ v).foldl framedListStep 0 = v.foldl framedListStep 0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    have hstep : (delimit (b :: u) ++ v).foldl framedListStep 0 =
        (delimit u ++ v).foldl framedListStep 2 := rfl
    rw [hstep, foldl_framedListStep_two_eq_zero (by simp), ih]

private theorem framedList_step_decomp : ∀ n (w : List Bool) (q : Fin 3),
    w.length ≤ n → (q = 0 ∨ q = 2) → w.foldl framedListStep q = 0 →
      (w = [] ∧ q = 0) ∨
        (hasFrame w = true ∧ (dropDelimited w).foldl framedListStep 0 = 0 ∧
          (dropDelimited w).length < w.length) := by
  intro n
  induction n with
  | zero =>
    intro w q hw _ hfold
    cases w with
    | nil => exact Or.inl ⟨rfl, hfold⟩
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w q hw hq hfold
    match w with
    | [] => exact Or.inl ⟨rfl, hfold⟩
    | false :: v =>
      right
      have h0 : v.foldl framedListStep 0 = 0 := by
        rcases hq with rfl | rfl <;> exact hfold
      refine ⟨by simp [hasFrame, hasFrameStep, foldl_hasFrameStep_two], h0, by simp [dropDelimited]⟩
    | [true] =>
      exfalso
      rcases hq with rfl | rfl <;> exact absurd hfold (by decide)
    | true :: b :: v =>
      have hv : v.length ≤ n := by simp at hw; omega
      have hfold2 : v.foldl framedListStep 2 = 0 := by
        rcases hq with rfl | rfl <;> exact hfold
      rcases ih v 2 hv (Or.inr rfl) hfold2 with ⟨_, h20⟩ | ⟨hfr, hdrop, hlt⟩
      · exact absurd h20 (by decide)
      · right
        refine ⟨?_, by simpa [dropDelimited] using hdrop, by simp [dropDelimited]; omega⟩
        change decide ((true :: b :: v).foldl hasFrameStep 0 = 2) = true
        exact hfr

private theorem isFramedList_eq_true_iff (w : List Bool) :
    isFramedList w = true ↔ w ∈ Set.range (encList encBits) := by
  constructor
  · intro hw
    have hfold : w.foldl framedListStep 0 = 0 := of_decide_eq_true hw
    suffices h : ∀ n (w : List Bool), w.length ≤ n →
        w.foldl framedListStep 0 = 0 → w ∈ Set.range (encList encBits) from
      h w.length w le_rfl hfold
    intro n
    induction n with
    | zero =>
      intro w hlen _
      cases w with
      | nil => exact ⟨[], rfl⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro w hlen hfold
      rcases framedList_step_decomp w.length w 0 le_rfl (Or.inl rfl) hfold with
        ⟨rfl, _⟩ | ⟨hfr, hdrop, hlt⟩
      · exact ⟨[], rfl⟩
      · obtain ⟨us, hus⟩ := ih (dropDelimited w) (by omega) hdrop
        refine ⟨undelimit w :: us, ?_⟩
        rw [encList_cons, encBits_apply, hus]
        exact ((hasFrame_eq_true_iff w).mp hfr).symm
  · rintro ⟨us, rfl⟩
    simp only [isFramedList, decide_eq_true_eq]
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [encList_cons, encBits_apply, foldl_framedListStep_frame_append, ih]

private theorem range_encList_encBits_mem_L : Set.range (encList encBits) ∈ L encBits :=
  ⟨isFramedList,
    ComputableInLogSpace.of_foldl_bool (0 : Fin 3) framedListStep (fun q => decide (q = 0))
      fun _ => rfl,
    fun w => (isFramedList_eq_true_iff w).symm⟩

private theorem range_encList_mem_L {α : Type} {e : α ↪ List Bool}
    (he : Set.range e ∈ L encBits) : Set.range (encList e) ∈ L encBits := by
  classical
  obtain ⟨v, hv, hrv⟩ := he
  let S : Set (List (List Bool)) := {us | ∀ u ∈ us, u ∈ Set.range e}
  have hS : S ∈ L (encList encBits) := by
    have hmN : ComputableInLogSpace (fun us : List (List Bool) => us.length)
        (encList encBits) encNat :=
      ComputableInLogSpace.listLength.unaryToBinary_inSpace.computableInLogSpace
    have hm_poly : PolyBounded (fun us : List (List Bool) => (encList encBits us).length)
        (fun us : List (List Bool) => us.length) :=
      PolyBounded.of_forall_le 1 1 fun us => by
        rw [pow_one]
        have := length_le_length_encList encBits us; omega
    have hget := (computableInLogSpace_listGetElem?_nat encBits).comp
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.snd encNat (encList encBits))
        (ComputableInLogSpace.fst encNat (encList encBits)))
    have hvi := hv.comp ((ComputableInLogSpace.optionGetD []).comp hget)
    have hall := (ComputableInLogSpace.bitsAll _root_.id).comp
      (computableInLogSpace_mapRangeBool hmN hm_poly hvi)
    refine ⟨fun us => ((List.range us.length).map fun i => v (us[i]?.getD [])).all _root_.id,
      hall, fun us => ?_⟩
    simp only [S, Set.mem_ofPred_eq, List.all_eq_true, List.mem_map, List.mem_range,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, id_eq]
    constructor
    · intro h i hi
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact (hrv _).mp (h _ (List.getElem_mem hi))
    · intro h u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hi' := h i hi
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at hi'
      exact (hrv _).mpr hi'
  have himg := image_mem_L_of_range_mem_L hS range_encList_encBits_mem_L
  have heq : encList encBits '' S = Set.range (encList e) := by
    ext w
    constructor
    · rintro ⟨us, hus, rfl⟩
      suffices ∀ (l : List (List Bool)), (∀ u ∈ l, ∃ a : α, e a = u) →
          ∃ xs : List α, xs.map e = l by
        obtain ⟨xs, rfl⟩ := this us hus
        exact ⟨xs, encList_eq_encList_bits_map e xs⟩
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons u l ih =>
        obtain ⟨a, ha⟩ := hl u (List.mem_cons_self ..)
        obtain ⟨xs, hxs⟩ := ih fun u' hu' => hl u' (List.mem_cons_of_mem _ hu')
        exact ⟨a :: xs, by simp [ha, hxs]⟩
    · rintro ⟨xs, rfl⟩
      refine ⟨xs.map e, fun u hu => ?_, (encList_eq_encList_bits_map e xs).symm⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨a, rfl⟩
  rwa [heq] at himg

private theorem range_comp_mem_L_of_surjective {α β : Type*} {f : α → β} {e : β → List Bool}
    (hf : Function.Surjective f) (he : Set.range e ∈ L encBits) :
    Set.range (e ∘ f) ∈ L encBits := by
  rwa [Set.range_comp, hf.range_eq, Set.image_univ]

private theorem range_encRawWeightedEdge_mem_L :
    Set.range encRawWeightedEdge ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun e : RawWeightedEdge => (e.u, e.v, e.weight))
    (fun ⟨u, v, w⟩ => ⟨⟨u, v, w⟩, rfl⟩)
    (range_encProd_mem_L range_encNat_mem_L
      (range_encProd_mem_L range_encNat_mem_L range_encNat_mem_L))

private theorem range_encWeightedGraphTriple_mem_L :
    Set.range (encProd encNat (encProd encWeightedEdgeList encNat)) ∈ L encBits :=
  range_encProd_mem_L range_encNat_mem_L
    (range_encProd_mem_L (range_encList_mem_L range_encRawWeightedEdge_mem_L)
      range_encNat_mem_L)

private theorem range_encWeightedGraphEdgeQuery_mem_L :
    Set.range encWeightedGraphEdgeQuery ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun q : WeightedGraphEdgeQuery => (q.numVerts, q.edges, q.queryIdx))
    (fun ⟨n, es, i⟩ => ⟨⟨n, es, i⟩, rfl⟩) range_encWeightedGraphTriple_mem_L

private theorem range_encWeightedGraphWeightBound_mem_L :
    Set.range encWeightedGraphWeightBound ∈ L encBits :=
  range_comp_mem_L_of_surjective
    (f := fun q : WeightedGraphWeightBound => (q.numVerts, q.edges, q.weightBound))
    (fun ⟨n, es, b⟩ => ⟨⟨n, es, b⟩, rfl⟩) range_encWeightedGraphTriple_mem_L

end LogSpaceMSF

/-- **Deterministic `FL` MSF search** ([Reingold2008]; [NisanTaShma1995]): computing the exact
`edges.length`-bit indicator mask of the canonical minimum spanning forest is computable in
deterministic logarithmic space on `MultiTapeTM`. -/
theorem computableInLogSpace_canonicalMSFMask :
    ComputableInLogSpace
      (fun G : RawWeightedMultigraph => canonicalMSFMask G.numVerts G.edges)
      encWeightedMultigraph
      encBits := by
  have hmU : ComputableInLogSpace (fun G : RawWeightedMultigraph => G.edges.length)
      encWeightedMultigraph encUnary :=
    ComputableInLogSpace.listLength.comp encWeightedMultigraph_edges_logSpace
  have hmN : ComputableInLogSpace (fun G : RawWeightedMultigraph => G.edges.length)
      encWeightedMultigraph encNat :=
    hmU.unaryToBinary_inSpace.computableInLogSpace
  have hm_poly : PolyBounded (fun G => (encWeightedMultigraph G).length)
      (fun G : RawWeightedMultigraph => G.edges.length) :=
    PolyBounded.of_forall_le 1 1 fun G => by
      have h1 : G.edges.length ≤ (encWeightedEdgeList G.edges).length :=
        length_le_length_encList encRawWeightedEdge G.edges
      have h2 := encWeightedMultigraph_edges_length_le G
      simp; omega
  have htoQ : ComputableInLogSpace
      (fun p : ℕ × RawWeightedMultigraph =>
        WeightedGraphEdgeQuery.mk p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedMultigraph) encWeightedGraphEdgeQuery := by
    have hi := ComputableInLogSpace.fst encNat encWeightedMultigraph
    have hG := ComputableInLogSpace.snd encNat encWeightedMultigraph
    have hn := encWeightedMultigraph_numVerts_logSpace.comp hG
    have hes := encWeightedMultigraph_edges_logSpace.comp hG
    exact (ComputableInLogSpace.pair hn (ComputableInLogSpace.pair hes hi)).congr fun _ => rfl
  have hsel : ComputableInLogSpace
      (fun p : ℕ × RawWeightedMultigraph =>
        canonicalMSFEdgeSelected p.snd.numVerts p.snd.edges p.fst)
      (encProd encNat encWeightedMultigraph) encBool :=
    computableInLogSpace_canonicalMSFEdgeSelected.comp htoQ
  exact computableInLogSpace_mapRangeBool hmN hm_poly hsel

/-- **`L` decision membership for MSF edge-membership** [Reingold2008]. -/
theorem MinSpanningForestEdgeMem_mem_L :
    MinSpanningForestEdgeMem ∈ L encWeightedGraphEdgeQuery :=
  ⟨fun q => canonicalMSFEdgeSelected q.numVerts q.edges q.queryIdx,
    computableInLogSpace_canonicalMSFEdgeSelected, fun _ => Iff.rfl⟩

/-- **`L` decision membership for MSF total-weight threshold** [Reingold2008]. -/
theorem MinSpanningForestWeightLe_mem_L :
    MinSpanningForestWeightLe ∈ L encWeightedGraphWeightBound :=
  ⟨fun inst => decide (canonicalMSFWeight inst.numVerts inst.edges ≤ inst.weightBound),
    computableInLogSpace_msfWeightLe, fun inst => by simp [MinSpanningForestWeightLe]⟩

private theorem L_subset_LogspaceUniformNC_two : L encBits ⊆ LogspaceUniformNC 2 := by
  intro A hA
  obtain ⟨k, State, _, ntm, c, h⟩ := L_subset_NL hA
  exact mem_LogspaceUniformNC_two_of_recognizesInSpace h.recognizesInSpace

/-- **`L`-uniform `NC²` decision membership for encoded MSF edge-membership** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestEdgeMem_image_mem_LUniformNC_two :
    (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two
    (image_mem_L_of_range_mem_L MinSpanningForestEdgeMem_mem_L
      range_encWeightedGraphEdgeQuery_mem_L)

/-- **`L`-uniform `NC²` decision membership for encoded MSF total-weight threshold** [Reingold2008]
[Borodin1977]. -/
theorem MinSpanningForestWeightLe_image_mem_LUniformNC_two :
    (encWeightedGraphWeightBound '' MinSpanningForestWeightLe : Language Bool) ∈
      LogspaceUniformNC 2 :=
  L_subset_LogspaceUniformNC_two
    (image_mem_L_of_range_mem_L MinSpanningForestWeightLe_mem_L
      range_encWeightedGraphWeightBound_mem_L)

/-! ### Part 3: Synchronous `CREW` PRAM, Brent Scheduling, `WordRAM` Compiler & Pointer-Jumping -/

/-- Elementary synchronous `CREW` PRAM word operation reading at most four shared-memory cells in
`[0, M)` from the stage's read-only memory snapshot. -/
inductive CREWOp (M : ℕ) where
  /-- Write a constant word `val`. -/
  | const (val : ℕ)
  /-- Copy shared memory cell `src`. -/
  | copy (src : Fin M)
  /-- Apply a `Cslib.WordRAM.BinOp` to shared cells `src₁` and `src₂`. -/
  | bin (f : BinOp) (src₁ src₂ : Fin M)
  /-- Bounds-checked indirect pointer jump: read `idx := mem[ptr]`, then read `mem[idx]` if
  `idx < M`, else `0`. -/
  | loadIndirect (ptr : Fin M)
  /-- Conditional selection: if `mem[condL] < mem[condR]` (`isLt = true`) or
  `mem[condL] = mem[condR]` (`isLt = false`), read `mem[thenSrc]`, else `mem[elseSrc]`. -/
  | condSelect (condL condR : Fin M) (isLt : Bool) (thenSrc elseSrc : Fin M)
  deriving DecidableEq, Repr

/-- Evaluate a `CREWOp M` on a read-only shared memory snapshot `mem : ℕ → ℕ`. -/
@[expose] def CREWOp.eval {M : ℕ} (mem : ℕ → ℕ) : CREWOp M → ℕ
  | .const v => v
  | .copy src => mem src.val
  | .bin f s₁ s₂ => f.eval (mem s₁.val) (mem s₂.val)
  | .loadIndirect ptr => if mem ptr.val < M then mem (mem ptr.val) else 0
  | .condSelect cL cR isLt tS eS =>
    let cond := if isLt then decide (mem cL.val < mem cR.val) else decide (mem cL.val = mem cR.val)
    if cond then mem tS.val else mem eS.val

/-- Word-width non-overflow condition for `CREWOp M` at word width `w`. -/
@[expose] def CREWOp.FitsOn {M : ℕ} (w : ℕ) (mem : ℕ → ℕ) : CREWOp M → Prop
  | .const v => Fits w v
  | .copy _ => True
  | .bin f s₁ s₂ => Fits w (f.eval (mem s₁.val) (mem s₂.val))
  | .loadIndirect _ => True
  | .condSelect _ _ _ _ _ => True

private theorem CREWOp.eval_congr {M : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) (op : CREWOp M) :
    op.eval mem₁ = op.eval mem₂ := by
  cases op with
  | const v => rfl
  | copy s => exact h s.val s.isLt
  | bin f s₁ s₂ => simp only [CREWOp.eval, h s₁.val s₁.isLt, h s₂.val s₂.isLt]
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    rw [h ptr.val ptr.isLt]
    split_ifs with hlt
    · exact h (mem₂ ptr.val) hlt
    · rfl
  | condSelect cL cR isLt tS eS =>
    simp only [CREWOp.eval, h cL.val cL.isLt, h cR.val cR.isLt, h tS.val tS.isLt, h eS.val eS.isLt]

private theorem CREWOp.fitsOn_congr {M w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : ∀ a, a < M → mem₁ a = mem₂ a) {op : CREWOp M} :
    op.FitsOn w mem₁ ↔ op.FitsOn w mem₂ := by
  cases op with
  | const _ | copy _ | loadIndirect _ | condSelect _ _ _ _ _ => exact Iff.rfl
  | bin f s₁ s₂ => simp only [CREWOp.FitsOn, h s₁.val s₁.isLt, h s₂.val s₂.isLt]

private theorem CREWOp.fits_eval {M w : ℕ} {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a)) {op : CREWOp M} (hop : op.FitsOn w mem) :
    Fits w (op.eval mem) := by
  cases op with
  | const v => exact hop
  | copy s => exact hmem s.val s.isLt
  | bin f s₁ s₂ => exact hop
  | loadIndirect ptr =>
    dsimp only [CREWOp.eval]
    split_ifs with hlt
    · exact hmem (mem ptr.val) hlt
    · exact fits_zero w
  | condSelect cL cR isLt tS eS =>
    dsimp only [CREWOp.eval]
    split_ifs <;> first | exact hmem tS.val tS.isLt | exact hmem eS.val eS.isLt

/-- Synchronous write-conflict-free `CREW` stage descriptor over `M` shared words and `P`
processors. Activation flags (`active`), write targets (`writeAddr`), and instructions (`op`) are
static (data-independent): `CREWOp` supports one-level indirect reads (`loadIndirect`) and value
muxing (`condSelect`), but not indirect writes or runtime-conditional writes. Word-width
non-overflow is enforced per reachable state along a schedule (`CREWScheduleFits`) rather than
universally across all `w`-bit memories, so `.bin .add`, `.bin .mul`, and `.bin .shiftLeft` are
genuinely inhabitable on active processors. -/
structure CREWStage (P M : ℕ) where
  /-- Whether processor `p` is active in this stage. -/
  active : Fin P → Bool
  /-- Target shared-memory cell written by processor `p` when active. -/
  writeAddr : Fin P → Fin M
  /-- Elementary `CREW` operation evaluated by processor `p` on the pre-stage memory snapshot. -/
  op : Fin P → CREWOp M
  /-- Write-conflict freedom (`CREW`): distinct active processors target distinct cells. -/
  disjoint_writes : ∀ p₁ p₂ : Fin P,
    active p₁ = true → active p₂ = true → writeAddr p₁ = writeAddr p₂ → p₁ = p₂

/-- Single-stage synchronous `CREW` memory transition: active processors commit their evaluated
words simultaneously while unwritten cells are preserved. -/
@[expose] def crewStageMem {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  match (List.finRange P).find? fun p => stage.active p && decide ((stage.writeAddr p).val = a) with
  | some p => (stage.op p).eval mem
  | none => mem a

private theorem crewStageMem_write {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {p : Fin P} (hp : stage.active p = true) :
    crewStageMem stage mem (stage.writeAddr p).val = (stage.op p).eval mem := by
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun q => stage.active q && decide ((stage.writeAddr q).val = (stage.writeAddr p).val)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf p (List.mem_finRange p)
    simp only [hp, decide_true, Bool.and_self] at hnone
    exact absurd trivial hnone
  | some q =>
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hqp : q = p := stage.disjoint_writes q p hq.1 hp (Fin.ext hq.2)
    subst hqp
    rfl

private theorem crewStageMem_unwritten {P M : ℕ} (stage : CREWStage P M) (mem : ℕ → ℕ)
    {a : ℕ} (h : ∀ p : Fin P, stage.active p = true → (stage.writeAddr p).val ≠ a) :
    crewStageMem stage mem a = mem a := by
  dsimp only [crewStageMem]
  have hnone : ((List.finRange P).find? fun p =>
      stage.active p && decide ((stage.writeAddr p).val = a)) = none := by
    rw [List.find?_eq_none]
    intro p _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    exact h p
  rw [hnone]

private theorem crewStageMem_fits {P M w : ℕ} (stage : CREWStage P M) {mem : ℕ → ℕ}
    (hmem : ∀ a, a < M → Fits w (mem a))
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem) :
    ∀ a, a < M → Fits w (crewStageMem stage mem a) := by
  intro a ha
  dsimp only [crewStageMem]
  cases hf : (List.finRange P).find?
      (fun p => stage.active p && decide ((stage.writeAddr p).val = a)) with
  | none => exact hmem a ha
  | some p =>
    have hp := List.find?_some hf
    rw [Bool.and_eq_true] at hp
    exact CREWOp.fits_eval hmem (hfits p hp.1)

/-- Shared-memory state after executing stages `0, …, k - 1` of a synchronous `CREW` schedule
`sched` starting from `mem`. -/
@[expose] def crewRunMemPrefix {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ)
    (k : ℕ) : ℕ → ℕ :=
  ((List.finRange T).take k).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Reachable-state word-width non-overflow condition for a `T`-stage `CREW` schedule `sched`
starting from `mem₀` at word width `w`: every active processor in every stage `t : Fin T`
satisfies `CREWOp.FitsOn w` on the reachable memory state `crewRunMemPrefix sched mem₀ t.val`. -/
@[expose] def CREWScheduleFits {P M T : ℕ} (sched : Fin T → CREWStage P M) (w : ℕ)
    (mem₀ : ℕ → ℕ) : Prop :=
  ∀ (t : Fin T) (p : Fin P), (sched t).active p = true →
    ((sched t).op p).FitsOn w (crewRunMemPrefix sched mem₀ t.val)

/-- Multi-stage synchronous `CREW` memory transition over `T` stages `0, …, T - 1`. -/
@[expose] def crewRunMem {P M T : ℕ} (sched : Fin T → CREWStage P M) (mem : ℕ → ℕ) : ℕ → ℕ :=
  (List.finRange T).foldl (fun acc t => crewStageMem (sched t) acc) mem

/-- Number of active processors in a single `CREW` stage. -/
@[expose] def crewStageWork {P M : ℕ} (stage : CREWStage P M) : ℕ :=
  ((List.finRange P).filter fun p => stage.active p).length

/-- Total active work `W` across all `T` stages of a `CREW` schedule. -/
@[expose] def crewActiveWork {P M T : ℕ} (sched : Fin T → CREWStage P M) : ℕ :=
  ((List.finRange T).map fun t => crewStageWork (sched t)).sum

/-- Active `(stage, processor)` tasks of a `CREW` schedule, forming a unit-time precedence DAG of
size `crewActiveWork sched` and span at most `T`. -/
abbrev ActiveTask {P M T : ℕ} (sched : Fin T → CREWStage P M) : Type :=
  {tp : Fin T × Fin P // (sched tp.fst).active tp.snd = true}

/-- Synchronous stage-barrier precedence relation on `ActiveTask sched`: every active task in
stage `t₁` precedes every active task in stage `t₂` for `t₁ < t₂`. -/
@[expose] def crewPrec {P M T : ℕ} (sched : Fin T → CREWStage P M)
    (x y : ActiveTask sched) : Prop :=
  x.val.fst < y.val.fst

private theorem wellFounded_crewPrec {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    WellFounded (crewPrec sched) :=
  InvImage.wf (fun x : ActiveTask sched => x.val.fst.val) wellFounded_lt

private theorem card_activeTask {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    Fintype.card (ActiveTask sched) = crewActiveWork sched := by
  have h1 : Fintype.card (ActiveTask sched) =
      (Finset.univ.filter fun tp : Fin T × Fin P => (sched tp.fst).active tp.snd = true).card :=
    Fintype.card_subtype _
  have h2 : (Finset.univ.filter fun tp : Fin T × Fin P =>
        (sched tp.fst).active tp.snd = true).card =
      ∑ t : Fin T, (Finset.univ.filter fun p : Fin P => (sched t).active p = true).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_filter]
  have h3 : ∀ t : Fin T,
      (Finset.univ.filter fun p : Fin P => (sched t).active p = true).card =
        crewStageWork (sched t) := fun t => by
    have hnd : ((List.finRange P).filter fun p => (sched t).active p).Nodup :=
      (List.nodup_finRange P).filter _
    rw [crewStageWork, ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext p
    simp
  rw [h1, h2]
  simp only [h3, crewActiveWork, Fin.sum_univ_def]

private theorem span_crewPrec_le {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    span (crewPrec sched) (fun _ => 1) ≤ T := by
  obtain ⟨c, hc, heq⟩ := exists_chain_sum_eq_span (wellFounded_crewPrec sched) (fun _ => 1)
  have hsum : (c.map fun _ => (1 : ℕ)).sum = c.length := by simp
  have hpw : (c.map fun x => x.val.fst).Pairwise (· < ·) := by
    have htr : c.Pairwise (Relation.TransGen (crewPrec sched)) :=
      List.isChain_iff_pairwise.mp (hc.imp fun {_ _} h => Relation.TransGen.single h)
    rw [List.pairwise_map]
    refine htr.imp fun {x y} hxy => ?_
    induction hxy with
    | single h => exact h
    | tail _ h ih => exact lt_trans ih h
  have hnd : (c.map fun x => x.val.fst).Nodup := hpw.imp fun h => ne_of_lt h
  have hlen : c.length ≤ T := by
    simpa only [List.length_map, Fintype.card_fin] using hnd.length_le_card
  omega

/-- **Brent greedy makespan bound for `CREW` schedules** ([Brent1974], Lemma 2; [CLRS2009],
Theorem 27.1): any greedy `p`-processor schedule of the active-task DAG of `sched` completes within
`crewActiveWork sched / p + T` parallel steps. -/
theorem greedy_makespan_le_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) {s : ActiveTask sched → ℕ}
    (hg : IsGreedy p (crewPrec sched) (fun _ => 1) s) :
    makespan (fun _ => 1) s ≤ crewActiveWork sched / p + T := by
  have h := hg.makespan_le_card_div_add_span (wellFounded_crewPrec sched) hp
  rw [card_activeTask] at h
  exact h.trans (Nat.add_le_add_left (span_crewPrec_le sched) _)

/-- **Brent's scheduling lemma for `CREW` schedules** ([Brent1974], Lemma 2): for every processor
count `p ≥ 1`, the active-task DAG of `sched` admits a feasible `p`-processor schedule satisfying
`p * makespan ≤ crewActiveWork sched + (p - 1) * T`. -/
theorem exists_brentSchedule_of_crewSchedule {P M T p : ℕ}
    (sched : Fin T → CREWStage P M) (hp : 0 < p) :
    ∃ s : ActiveTask sched → ℕ,
      IsFeasible p (crewPrec sched) (fun _ => 1) s ∧
      p * makespan (fun _ => 1) s ≤ crewActiveWork sched + (p - 1) * T := by
  obtain ⟨s, hfeas, hle⟩ := exists_isFeasible_mul_makespan_le p hp (wellFounded_crewPrec sched)
  rw [card_activeTask] at hle
  exact ⟨s, hfeas, hle.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (p - 1) (span_crewPrec_le sched)) _)⟩

/-- Shared-memory representation invariant: cells `[0, M)` of `WordRAM.Data 12` hold `w`-bit
words. -/
@[expose] def MemRepresents (M w : ℕ) (d : Data 12) : Prop :=
  ∀ a : ℕ, a < M → Fits w (d.mem a)

private def rAddr : Fin 12 := 0
private def rVal : Fin 12 := 1
private def rX : Fin 12 := 2
private def rY : Fin 12 := 3

private def compileCREWOp {M : ℕ} : CREWOp M → Code Basis.standard 12
  | .const v => .op (.const rVal v)
  | .copy src => .seq (.op (.const rAddr src.val)) (.op (.load rVal rAddr))
  | .bin f s₁ s₂ =>
    .seq (.op (.const rAddr s₁.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr s₂.val))
          (.seq (.op (.load rY rAddr)) (.op (.bin f rVal rX rY)))))
  | .loadIndirect ptr =>
    .seq (.op (.const rAddr ptr.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rY M))
          (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0)))))
  | .condSelect cL cR isLt tS eS =>
    .seq (.op (.const rAddr cL.val))
      (.seq (.op (.load rX rAddr))
        (.seq (.op (.const rAddr cR.val))
          (.seq (.op (.load rY rAddr))
            (.branch (if isLt then .lt rX rY else .eq rX rY)
              (.seq (.op (.const rAddr tS.val)) (.op (.load rVal rAddr)))
              (.seq (.op (.const rAddr eS.val)) (.op (.load rVal rAddr)))))))

private theorem isRandFree_compileCREWOp {M : ℕ} (op : CREWOp M) :
    (compileCREWOp op).IsRandFree := by
  cases op <;> simp [compileCREWOp, Code.IsRandFree]

private theorem execWithin_loadVal {M w : ℕ} (hM : Fits w M) (src : Fin M) (d : Data 12) :
    ∃ d' : Data 12,
      ExecWithin w (Code.seq (B := Basis.standard) (.op (.const rAddr src.val))
        (.op (.load rVal rAddr))) d d' 2 ∧
      d'.mem = d.mem ∧ d'.regs rVal = d.mem src.val := by
  have hs : Fits w src.val := src.isLt.trans hM
  let d₁ := d.set rAddr src.val
  refine ⟨d₁.set rVal (d₁.mem (d₁.regs rAddr)),
    ExecWithin.seq (ExecWithin.const hs) ExecWithin.load, rfl, ?_⟩
  simp [d₁, Data.set]

private theorem execWithin_loadReg_seq {M w k : ℕ} (hM : Fits w M) (rDst : Fin 12)
    (src : Fin M) (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₂ : Data 12, d₂.mem = d.mem → d₂.regs rDst = d.mem src.val →
      (∀ r, r ≠ rAddr → r ≠ rDst → d₂.regs r = d.regs r) →
      ∃ d', ExecWithin w rest d₂ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr src.val)) (.seq (.op (.load rDst rAddr)) rest))
      d d' (2 + k) ∧ P d' := by
  let d₁ := d.set rAddr src.val
  let d₂ := d₁.set rDst (d₁.mem (d₁.regs rAddr))
  have hdst : d₂.regs rDst = d.mem src.val := by simp [d₂, d₁, Data.set]
  have hoth : ∀ r, r ≠ rAddr → r ≠ rDst → d₂.regs r = d.regs r := fun r hra hrd => by
    simp [d₂, d₁, Data.set, Function.update_of_ne hrd, Function.update_of_ne hra]
  obtain ⟨d', hex, hP⟩ := hrest d₂ rfl hdst hoth
  exact ⟨d', (ExecWithin.seq (ExecWithin.const (src.isLt.trans hM))
    (ExecWithin.seq ExecWithin.load hex)).mono (by omega), hP⟩

private theorem execWithin_loadPair_seq {M w k : ℕ} (hM : Fits w M) (s₁ s₂ : Fin M)
    (rest : Code Basis.standard 12) {d : Data 12} {P : Data 12 → Prop}
    (hrest : ∀ d₄ : Data 12, d₄.mem = d.mem → d₄.regs rX = d.mem s₁.val →
      d₄.regs rY = d.mem s₂.val → ∃ d', ExecWithin w rest d₄ d' k ∧ P d') :
    ∃ d', ExecWithin w
      (.seq (.op (.const rAddr s₁.val))
        (.seq (.op (.load rX rAddr))
          (.seq (.op (.const rAddr s₂.val))
            (.seq (.op (.load rY rAddr)) rest)))) d d' (4 + k) ∧ P d' := by
  obtain ⟨d', hex, hP⟩ := execWithin_loadReg_seq hM rX s₁
    (.seq (.op (.const rAddr s₂.val)) (.seq (.op (.load rY rAddr)) rest))
    (k := 2 + k) (d := d) (P := P) fun d₂ hmem₂ hrx₂ _ =>
      execWithin_loadReg_seq hM rY s₂ rest (k := k) (d := d₂) (P := P) fun d₄ hmem₄ hry₄ hoth₄ =>
        hrest d₄ (hmem₄.trans hmem₂)
          ((hoth₄ rX (by decide) (by decide)).trans hrx₂) (hmem₂ ▸ hry₄)
  exact ⟨d', hex.mono (by omega), hP⟩

private theorem execWithin_compileCREWOp {M w : ℕ} (hM : Fits w M) (op : CREWOp M)
    (d : Data 12) (hop : op.FitsOn w d.mem) :
    ∃ d' : Data 12,
      ExecWithin w (compileCREWOp op) d d' 8 ∧
      d'.mem = d.mem ∧ d'.regs rVal = op.eval d.mem := by
  cases op with
  | const v =>
    refine ⟨d.set rVal v, (ExecWithin.const hop).mono (by omega), rfl, ?_⟩
    simp [Data.set, CREWOp.eval]
  | copy src =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadVal hM src d
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | bin f s₁ s₂ =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM s₁ s₂ (.op (.bin f rVal rX rY))
      (k := 1) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.bin f s₁ s₂).eval d.mem)
      fun d₄ hmem₄ hrx hry => by
        have hbin_fit : Fits w (f.eval (d₄.regs rX) (d₄.regs rY)) := by
          rw [hrx, hry]
          exact hop
        refine ⟨d₄.set rVal (f.eval (d₄.regs rX) (d₄.regs rY)), ExecWithin.bin hbin_fit,
          hmem₄, ?_⟩
        simp [Data.set, hrx, hry, CREWOp.eval]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | loadIndirect ptr =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadReg_seq hM rX ptr
      (.seq (.op (.const rY M))
        (.branch (.lt rX rY) (.op (.load rVal rX)) (.op (.const rVal 0))))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧ d'.regs rVal = (CREWOp.loadIndirect ptr).eval d.mem)
      fun d₂ hmem₂ hrx₂ _ => by
        let d₃ := d₂.set rY M
        have hrx : d₃.regs rX = d.mem ptr.val := by
          have hne : rX ≠ rY := by decide
          simpa [d₃, Data.set, Function.update_of_ne hne] using hrx₂
        have hry : d₃.regs rY = M := by simp [d₃, Data.set]
        by_cases hlt : d.mem ptr.val < M
        · have hcond : (Cond.lt rX rY).Holds d₃ := by
            change d₃.regs rX < d₃.regs rY
            rw [hrx, hry]
            exact hlt
          refine ⟨d₃.set rVal (d₃.mem (d₃.regs rX)),
            (ExecWithin.seq (ExecWithin.const hM)
              (ExecWithin.branch_pos hcond ExecWithin.load)).mono (by omega), hmem₂, ?_⟩
          change d₃.mem (d₃.regs rX) = (CREWOp.loadIndirect ptr).eval d.mem
          rw [hrx]
          simp only [d₃, Data.set, hmem₂, CREWOp.eval, hlt, ↓reduceIte]
        · have hcond : ¬ (Cond.lt rX rY).Holds d₃ := by
            change ¬ (d₃.regs rX < d₃.regs rY)
            rw [hrx, hry]
            exact hlt
          refine ⟨d₃.set rVal 0,
            (ExecWithin.seq (ExecWithin.const hM)
              (ExecWithin.branch_neg hcond (ExecWithin.const (fits_zero w)))).mono (by omega),
            hmem₂, ?_⟩
          simp [d₃, Data.set, CREWOp.eval, hlt]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩
  | condSelect cL cR isLt tS eS =>
    obtain ⟨d', hex, hmem, hval⟩ := execWithin_loadPair_seq hM cL cR
      (.branch (if isLt then .lt rX rY else .eq rX rY)
        (.seq (.op (.const rAddr tS.val)) (.op (.load rVal rAddr)))
        (.seq (.op (.const rAddr eS.val)) (.op (.load rVal rAddr))))
      (k := 4) (d := d)
      (P := fun d' => d'.mem = d.mem ∧
        d'.regs rVal = (CREWOp.condSelect cL cR isLt tS eS).eval d.mem)
      fun d₄ hmem₄ hrx hry => by
        have hholds : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄ ↔
            (if isLt then decide (d.mem cL.val < d.mem cR.val)
              else decide (d.mem cL.val = d.mem cR.val)) = true := by
          cases isLt <;> simp [Cond.Holds, hrx, hry]
        by_cases hcond : (if isLt then Cond.lt rX rY else Cond.eq rX rY).Holds d₄
        · have htrue := hholds.mp hcond
          obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadVal hM tS d₄
          refine ⟨d₆, (ExecWithin.branch_pos hcond hex₆).mono (by omega), hmem₆.trans hmem₄, ?_⟩
          simp [hval₆, hmem₄, CREWOp.eval, htrue]
        · have hfalse : (if isLt then decide (d.mem cL.val < d.mem cR.val)
              else decide (d.mem cL.val = d.mem cR.val)) = false :=
            Bool.eq_false_iff.mpr (mt hholds.mpr hcond)
          obtain ⟨d₆, hex₆, hmem₆, hval₆⟩ := execWithin_loadVal hM eS d₄
          refine ⟨d₆, (ExecWithin.branch_neg hcond hex₆).mono (by omega), hmem₆.trans hmem₄, ?_⟩
          simp [hval₆, hmem₄, CREWOp.eval, hfalse]
    exact ⟨d', hex.mono (by omega), hmem, hval⟩

private def compilePass1 {P M : ℕ} (stage : CREWStage P M) :
    List (Fin P × ℕ) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | (p, k) :: rest =>
    .seq
      (.seq (compileCREWOp (stage.op p))
        (.seq (.op (.const rAddr (M + k))) (.op (.store rAddr rVal))))
      (compilePass1 stage rest)

private theorem isRandFree_compilePass1 {P M : ℕ} (stage : CREWStage P M)
    (ps : List (Fin P × ℕ)) : (compilePass1 stage ps).IsRandFree := by
  induction ps with
  | nil => trivial
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    exact ⟨⟨isRandFree_compileCREWOp _, trivial, trivial⟩, ih⟩

private theorem execWithin_compilePass1 {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem₀)
    (ps : List (Fin P × ℕ))
    (hact : ∀ pk ∈ ps, stage.active pk.fst = true ∧ pk.snd < P)
    (hnd : (ps.map Prod.snd).Nodup)
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d₁ : Data 12,
      ExecWithin w (compilePass1 stage ps) d d₁ (10 * ps.length + 1) ∧
      (∀ a, a < M → d₁.mem a = mem₀ a) ∧
      (∀ pk ∈ ps, d₁.mem (M + pk.snd) = (stage.op pk.fst).eval mem₀) ∧
      (∀ j, (∀ pk ∈ ps, j ≠ M + pk.snd) → d₁.mem j = d.mem j) := by
  induction ps generalizing d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, hd, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    have hpk := hact (p, k) List.mem_cons_self
    have hM_fit : Fits w M := by unfold Fits; omega
    have hMk_fit : Fits w (M + k) := by unfold Fits; omega
    have hop_d : (stage.op p).FitsOn w d.mem := (CREWOp.fitsOn_congr hd).mpr (hfits p hpk.1)
    obtain ⟨d_op, hex_op, hmem_op, hval_op⟩ := execWithin_compileCREWOp hM_fit (stage.op p) d hop_d
    have hval_mem0 : d_op.regs rVal = (stage.op p).eval mem₀ :=
      hval_op.trans (CREWOp.eval_congr hd (stage.op p))
    let d_addr := d_op.set rAddr (M + k)
    let d_st := d_addr.write (d_addr.regs rAddr) (d_addr.regs rVal)
    have hst_addr : d_addr.regs rAddr = M + k := by simp [d_addr, Data.set]
    have hst_val : d_addr.regs rVal = (stage.op p).eval mem₀ := by
      have hne : rVal ≠ rAddr := by decide
      simp only [d_addr, Data.set, Function.update_of_ne hne]
      exact hval_mem0
    have hstep_exec : ExecWithin w
        (.seq (compileCREWOp (stage.op p))
          (.seq (.op (.const rAddr (M + k))) (.op (.store rAddr rVal)))) d d_st 10 :=
      (ExecWithin.seq hex_op (ExecWithin.seq (ExecWithin.const hMk_fit) ExecWithin.store)).mono
        (by omega)
    have hd_st_mem : ∀ x, d_st.mem x = Function.update d.mem (M + k) ((stage.op p).eval mem₀) x :=
      fun x => by
        change Function.update d_addr.mem (d_addr.regs rAddr) (d_addr.regs rVal) x = _
        rw [hst_addr, hst_val]
        have : d_addr.mem = d.mem := hmem_op
        rw [this]
    have hd_st_low : ∀ a, a < M → d_st.mem a = mem₀ a := fun a ha => by
      have hne : a ≠ M + k := by omega
      rw [hd_st_mem a, Function.update_of_ne hne, hd a ha]
    have hact_rest : ∀ q ∈ rest, stage.active q.fst = true ∧ q.snd < P := fun q hq =>
      hact q (List.mem_cons_of_mem _ hq)
    obtain ⟨hk_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd
    obtain ⟨d₁, hex_rest, hlow, hbuf, hpres⟩ := ih hact_rest hnd_rest d_st hd_st_low
    refine ⟨d₁, (ExecWithin.seq hstep_exec hex_rest).mono (by simp only [List.length_cons]; omega),
      hlow, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · have hne_all : ∀ r ∈ rest, M + k ≠ M + r.snd := fun r hr heq =>
          hk_not_mem (List.mem_map.mpr ⟨r, hr, by omega⟩)
        rw [hpres (M + k) hne_all, hd_st_mem (M + k), Function.update_self]
      · exact hbuf q hqr
    · intro j hj
      have hj_ne : j ≠ M + k := hj (p, k) List.mem_cons_self
      have hj_rest : ∀ r ∈ rest, j ≠ M + r.snd := fun r hr => hj r (List.mem_cons_of_mem _ hr)
      rw [hpres j hj_rest, hd_st_mem j, Function.update_of_ne hj_ne]

private def compilePass2 {P M : ℕ} (stage : CREWStage P M) :
    List (Fin P × ℕ) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | (p, k) :: rest =>
    .seq
      (.seq (.op (.const rAddr (M + k)))
        (.seq (.op (.load rVal rAddr))
          (.seq (.op (.const rAddr (stage.writeAddr p).val)) (.op (.store rAddr rVal)))))
      (compilePass2 stage rest)

private theorem isRandFree_compilePass2 {P M : ℕ} (stage : CREWStage P M)
    (ps : List (Fin P × ℕ)) : (compilePass2 stage ps).IsRandFree := by
  induction ps with
  | nil => trivial
  | cons pk rest ih => exact ⟨⟨trivial, trivial, trivial, trivial⟩, ih⟩

private theorem execWithin_compilePass2 {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (ps : List (Fin P × ℕ))
    (hk_lt : ∀ pk ∈ ps, pk.snd < P)
    (hnd_w : (ps.map fun pk => (stage.writeAddr pk.fst).val).Nodup)
    (d : Data 12)
    (hbuf : ∀ pk ∈ ps, d.mem (M + pk.snd) = (stage.op pk.fst).eval mem₀) :
    ∃ d₂ : Data 12,
      ExecWithin w (compilePass2 stage ps) d d₂ (4 * ps.length + 1) ∧
      (∀ pk ∈ ps, d₂.mem (stage.writeAddr pk.fst).val = (stage.op pk.fst).eval mem₀) ∧
      (∀ a, (∀ pk ∈ ps, a ≠ (stage.writeAddr pk.fst).val) → d₂.mem a = d.mem a) := by
  induction ps generalizing d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, (fun _ h => by cases h), fun _ _ => rfl⟩
  | cons pk rest ih =>
    rcases pk with ⟨p, k⟩
    have hMk_fit : Fits w (M + k) := by
      have := hk_lt (p, k) List.mem_cons_self
      unfold Fits; omega
    have hw_fit : Fits w (stage.writeAddr p).val := by
      have := (stage.writeAddr p).isLt
      unfold Fits; omega
    let d₁ := d.set rAddr (M + k)
    let d₂ := d₁.set rVal (d₁.mem (d₁.regs rAddr))
    let d₃ := d₂.set rAddr (stage.writeAddr p).val
    let d_st := d₃.write (d₃.regs rAddr) (d₃.regs rVal)
    have hst_addr : d₃.regs rAddr = (stage.writeAddr p).val := by simp [d₃, Data.set]
    have hst_val : d₃.regs rVal = (stage.op p).eval mem₀ := by
      have hv : d₁.mem (d₁.regs rAddr) = (stage.op p).eval mem₀ := by
        simpa [d₁, Data.set] using hbuf (p, k) List.mem_cons_self
      have hne : rVal ≠ rAddr := by decide
      simp only [d₃, d₂, Data.set, Function.update_of_ne hne, Function.update_self]
      exact hv
    have hstep : ExecWithin (B := Basis.standard) w
        (.seq (.op (.const rAddr (M + k)))
          (.seq (.op (.load rVal rAddr))
            (.seq (.op (.const rAddr (stage.writeAddr p).val)) (.op (.store rAddr rVal)))))
        d d_st 4 :=
      (ExecWithin.seq (ExecWithin.const hMk_fit)
        (ExecWithin.seq ExecWithin.load
          (ExecWithin.seq (ExecWithin.const hw_fit) ExecWithin.store))).mono (by omega)
    have hd_st_mem : ∀ x, d_st.mem x =
        Function.update d.mem (stage.writeAddr p).val ((stage.op p).eval mem₀) x := fun x => by
      change Function.update d₃.mem (d₃.regs rAddr) (d₃.regs rVal) x = _
      rw [hst_addr, hst_val]
      rfl
    have hbuf_rest : ∀ q ∈ rest, d_st.mem (M + q.snd) = (stage.op q.fst).eval mem₀ := fun q hq => by
      have hne : M + q.snd ≠ (stage.writeAddr p).val := by
        have := (stage.writeAddr p).isLt; omega
      rw [hd_st_mem (M + q.snd), Function.update_of_ne hne]
      exact hbuf q (List.mem_cons_of_mem _ hq)
    obtain ⟨hw_not_mem, hnd_rest⟩ := List.nodup_cons.mp hnd_w
    obtain ⟨df, hex_rest, hwr, hpres⟩ := ih (fun q hq => hk_lt q (List.mem_cons_of_mem _ hq))
      hnd_rest d_st hbuf_rest
    refine ⟨df, (ExecWithin.seq hstep hex_rest).mono (by simp only [List.length_cons]; omega),
      ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hqr
      · have hne_all : ∀ r ∈ rest, (stage.writeAddr p).val ≠ (stage.writeAddr r.fst).val :=
          fun r hr heq => hw_not_mem (List.mem_map.mpr ⟨r, hr, heq.symm⟩)
        rw [hpres _ hne_all, hd_st_mem _, Function.update_self]
      · exact hwr q hqr
    · intro a ha
      have ha_ne : a ≠ (stage.writeAddr p).val := ha (p, k) List.mem_cons_self
      have ha_rest : ∀ r ∈ rest, a ≠ (stage.writeAddr r.fst).val := fun r hr =>
        ha r (List.mem_cons_of_mem _ hr)
      rw [hpres a ha_rest, hd_st_mem a, Function.update_of_ne ha_ne]

private def compileStage {P M : ℕ} (stage : CREWStage P M) : Code Basis.standard 12 :=
  let ps := ((List.finRange P).filter fun p => stage.active p).zipIdx
  .seq (compilePass1 stage ps) (compilePass2 stage ps)

private theorem isRandFree_compileStage {P M : ℕ} (stage : CREWStage P M) :
    (compileStage stage).IsRandFree :=
  ⟨isRandFree_compilePass1 _ _, isRandFree_compilePass2 _ _⟩

private theorem execWithin_compileStage {P M w : ℕ} (stage : CREWStage P M)
    (hPM : P + M < 2 ^ w) (mem₀ : ℕ → ℕ)
    (hfits : ∀ p : Fin P, stage.active p = true → (stage.op p).FitsOn w mem₀)
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileStage stage) d d' (14 * crewStageWork stage + 2) ∧
      ∀ a, a < M → d'.mem a = crewStageMem stage mem₀ a := by
  let acts := (List.finRange P).filter fun p => stage.active p
  let ps := acts.zipIdx
  have hlen_acts : acts.length ≤ P := by
    simpa only [List.length_finRange] using List.length_filter_le (fun p => stage.active p)
      (List.finRange P)
  have hlen_ps : ps.length = crewStageWork stage := List.length_zipIdx
  have hact_ps : ∀ pk ∈ ps, stage.active pk.fst = true ∧ pk.snd < P := by
    intro pk hpk
    have ⟨hmem, hlt⟩ : pk.fst ∈ acts ∧ pk.snd < acts.length := by
      have h := List.mem_iff_getElem?.mp hpk
      obtain ⟨idx, hidx⟩ := h
      have hi : idx < acts.length := by
        by_contra hge
        have hge_ps : idx ≥ ps.length := by
          rw [List.length_zipIdx]
          omega
        rw [List.getElem?_eq_none hge_ps] at hidx
        cases hidx
      rw [List.getElem?_eq_getElem (List.length_zipIdx.symm ▸ hi)] at hidx
      injection hidx with heq
      rw [List.getElem_zipIdx] at heq
      rcases pk with ⟨p, k⟩
      injection heq with hp hk
      subst hp hk
      exact ⟨List.getElem_mem hi, by omega⟩
    exact ⟨(List.mem_filter.mp hmem).2, lt_of_lt_of_le hlt hlen_acts⟩
  have hnd_snd : (ps.map Prod.snd).Nodup := by
    have hmap : ps.map Prod.snd = List.range acts.length := by
      refine List.ext_getElem (by simp [ps]) fun i hi _ => ?_
      simp [ps]
    rw [hmap]
    exact List.nodup_range
  have hmap_fst : ps.map Prod.fst = acts := by
    refine List.ext_getElem (by simp [ps]) fun i hi _ => ?_
    simp [ps]
  have hnd_w : (ps.map fun pk => (stage.writeAddr pk.fst).val).Nodup := by
    have hcomp : (ps.map fun pk => (stage.writeAddr pk.fst).val) =
        acts.map fun p => (stage.writeAddr p).val := by
      rw [← hmap_fst, List.map_map]
      rfl
    rw [hcomp]
    refine ((List.nodup_finRange P).filter _).map_on fun p₁ hp₁ p₂ hp₂ heq => ?_
    exact stage.disjoint_writes p₁ p₂ (List.mem_filter.mp hp₁).2
      (List.mem_filter.mp hp₂).2 (Fin.ext heq)
  obtain ⟨d₁, hex₁, hlow₁, hbuf₁, _⟩ :=
    execWithin_compilePass1 stage hPM mem₀ hfits ps hact_ps hnd_snd d hd
  obtain ⟨d₂, hex₂, hwr₂, hpres₂⟩ :=
    execWithin_compilePass2 stage hPM mem₀ ps (fun pk hpk => (hact_ps pk hpk).2) hnd_w d₁ hbuf₁
  have hsteps : 10 * ps.length + 1 + (4 * ps.length + 1) ≤ 14 * crewStageWork stage + 2 := by
    rw [hlen_ps]
    omega
  refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono hsteps, fun a ha => ?_⟩
  by_cases hex : ∃ p : Fin P, stage.active p = true ∧ (stage.writeAddr p).val = a
  · obtain ⟨p, hp, hwa⟩ := hex
    have hp_acts : p ∈ acts := List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
    have hp_map : p ∈ ps.map Prod.fst := by rwa [hmap_fst]
    obtain ⟨pk, hpk, hpfst⟩ := List.mem_map.mp hp_map
    have hwr := hwr₂ pk hpk
    rw [hpfst, hwa] at hwr
    rw [hwr, ← hwa, crewStageMem_write stage mem₀ hp]
  · push Not at hex
    have hna : ∀ pk ∈ ps, a ≠ (stage.writeAddr pk.fst).val := fun pk hpk heq =>
      hex pk.fst (hact_ps pk hpk).1 heq.symm
    rw [hpres₂ a hna, hlow₁ a ha, crewStageMem_unwritten stage mem₀ hex]

private def compileStageList {P M T : ℕ} (sched : Fin T → CREWStage P M) :
    List (Fin T) → Code Basis.standard 12
  | [] => .op (.copy 0 0)
  | t :: ts => .seq (compileStage (sched t)) (compileStageList sched ts)

private theorem isRandFree_compileStageList {P M T : ℕ} (sched : Fin T → CREWStage P M)
    (ts : List (Fin T)) : (compileStageList sched ts).IsRandFree := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨isRandFree_compileStage _, ih⟩

private theorem execWithin_compileStageList {P M T w : ℕ} (sched : Fin T → CREWStage P M)
    (hPM : P + M < 2 ^ w) (ts : List (Fin T)) (mem₀ : ℕ → ℕ)
    (hmem₀ : ∀ a, a < M → Fits w (mem₀ a))
    (hfits : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
      (sched ts[i]).active p = true →
      ((sched ts[i]).op p).FitsOn w
        ((ts.take i).foldl (fun acc t => crewStageMem (sched t) acc) mem₀))
    (d : Data 12) (hd : ∀ a, a < M → d.mem a = mem₀ a) :
    ∃ d' : Data 12,
      ExecWithin w (compileStageList sched ts) d d'
        (14 * (ts.map fun t => crewStageWork (sched t)).sum + 2 * ts.length + 1) ∧
      (∀ a, a < M → Fits w (d'.mem a)) ∧
      ∀ a, a < M →
        d'.mem a = (ts.foldl (fun acc t => crewStageMem (sched t) acc) mem₀) a := by
  induction ts generalizing mem₀ d with
  | nil =>
    refine ⟨d.set 0 (d.regs 0), ExecWithin.copy, fun a ha => hd a ha ▸ hmem₀ a ha, hd⟩
  | cons t ts ih =>
    have hfits₀ : ∀ p : Fin P, (sched t).active p = true → ((sched t).op p).FitsOn w mem₀ :=
      fun p hp => hfits 0 (Nat.zero_lt_succ ts.length) p hp
    obtain ⟨d₁, hex₁, hmem₁⟩ := execWithin_compileStage (sched t) hPM mem₀ hfits₀ d hd
    have hfits₁ : ∀ a, a < M → Fits w (crewStageMem (sched t) mem₀ a) :=
      crewStageMem_fits (sched t) hmem₀ hfits₀
    have hfits_tail : ∀ (i : ℕ) (hi : i < ts.length) (p : Fin P),
        (sched ts[i]).active p = true →
        ((sched ts[i]).op p).FitsOn w
          ((ts.take i).foldl (fun acc s => crewStageMem (sched s) acc)
            (crewStageMem (sched t) mem₀)) :=
      fun i hi p hp => hfits (i + 1) (Nat.succ_lt_succ hi) p hp
    obtain ⟨d₂, hex₂, hfits₂, hmem₂⟩ := ih (crewStageMem (sched t) mem₀) hfits₁ hfits_tail d₁ hmem₁
    refine ⟨d₂, (ExecWithin.seq hex₁ hex₂).mono ?_, hfits₂, hmem₂⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Per-schedule two-pass write-buffered unrolling of a static-write synchronous `CREW` schedule
into a straight-line deterministic `rand`-free `Cslib.WordRAM.Code Basis.standard 12` of code
length `Θ(W + T)` (statically filtering inactive processors; Pass 1 buffers outputs in `[M, M + P)`
while preserving `[0, M)`). -/
def compileCREWToWordRAM {P M T : ℕ}
    (sched : Fin T → CREWStage P M) : Code Basis.standard 12 :=
  compileStageList sched (List.finRange T)

/-- **Per-schedule work-time `WordRAM` lowering of static-write synchronous `CREW` schedules**
(original two-pass unroller implementing the work-time principle of [Brent1974], Lemma 2): for any
`T`-stage static-write `CREW` schedule of active work `W` (`active`, `writeAddr`, and `op` are
data-independent; no indirect or runtime-conditional writes), `compileCREWToWordRAM sched` unrolls
all `T` stages and `W` active operations into a straight-line `rand`-free
`Cslib.WordRAM.Code Basis.standard 12` AST of length `Θ(W + T)` (not an `O(1)`-code-size uniform
`WordRAM` interpreter). On every initial memory `initMem` satisfying `MemRepresents M w initMem`
and reachable-state non-overflow `CREWScheduleFits sched w initMem.mem`, it executes within
`14 * W + 2 * T + 1` instructions (`ExecWithin`), using `[M, M + P)` as a Pass 1 scratch buffer
while preserving `[0, M)` and computing the exact final memory state `crewRunMem`. -/
theorem execWithin_compileCREWToWordRAM {P M T w : ℕ}
    (sched : Fin T → CREWStage P M) (hfit : P + M < 2 ^ w) :
    (compileCREWToWordRAM sched).IsRandFree ∧
      ∀ initMem : Data 12, MemRepresents M w initMem →
        CREWScheduleFits sched w initMem.mem →
        ∃ finalMem : Data 12,
          ExecWithin w (compileCREWToWordRAM sched) initMem finalMem
            (14 * crewActiveWork sched + 2 * T + 1) ∧
          MemRepresents M w finalMem ∧
          ∀ a : Fin M, finalMem.mem a.val = crewRunMem sched initMem.mem a.val := by
  refine ⟨isRandFree_compileStageList sched _, fun initMem hinit hsched => ?_⟩
  have hfits_list : ∀ (i : ℕ) (hi : i < (List.finRange T).length) (p : Fin P),
      (sched (List.finRange T)[i]).active p = true →
      ((sched (List.finRange T)[i]).op p).FitsOn w
        (((List.finRange T).take i).foldl (fun acc t => crewStageMem (sched t) acc)
          initMem.mem) := by
    intro i hi p hp
    have hiT : i < T := by simpa only [List.length_finRange] using hi
    have hget : (List.finRange T)[i] = ⟨i, hiT⟩ := List.getElem_finRange hi
    rw [hget] at hp ⊢
    exact hsched ⟨i, hiT⟩ p hp
  obtain ⟨df, hex, hfits, hmem⟩ := execWithin_compileStageList sched hfit
    (List.finRange T) initMem.mem hinit hfits_list initMem (fun _ _ => rfl)
  refine ⟨df, ?_, hfits, fun a => hmem a.val a.isLt⟩
  simpa only [compileCREWToWordRAM, crewActiveWork, List.length_finRange] using hex

/-- Single-round synchronous `CREW` pointer-jumping stage (`parent[v] := parent[parent[v]]`) over
`n` vertices in shared memory `[0, n)` [ChongHanLam2001]. -/
@[expose] def boruvkaPointerJumpStage (n : ℕ) : CREWStage n n where
  active _ := true
  writeAddr v := v
  op v := .loadIndirect v
  disjoint_writes _ _ _ _ h := h

/-- `R`-round parallel pointer-jumping `CREW` schedule over `n` vertices. -/
@[expose] def pointerJumpSchedule (n R : ℕ) : Fin R → CREWStage n n :=
  fun _ => boruvkaPointerJumpStage n

private theorem crewStageMem_pointerJump {n : ℕ} {mem : ℕ → ℕ}
    (hdom : ∀ v < n, mem v < n) {v : ℕ} (hv : v < n) :
    crewStageMem (boruvkaPointerJumpStage n) mem v = mem (mem v) := by
  have h := crewStageMem_write (boruvkaPointerJumpStage n) mem (p := ⟨v, hv⟩) rfl
  simpa only [boruvkaPointerJumpStage, CREWOp.eval, hdom v hv, ↓reduceIte] using h

/-- **`2^R`-doubling law for parallel pointer-jumping**: running `pointerJumpSchedule n R` on a
parent array `mem` over `[0, n)` has exact active work `n * R` and computes `mem^[2 ^ R] v` for
every vertex `v : Fin n`. -/
theorem crewRunMem_pointerJump_eq_iterate {n R : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n) :
    crewActiveWork (pointerJumpSchedule n R) = n * R ∧
      ∀ v : Fin n, crewRunMem (pointerJumpSchedule n R) mem v.val = mem^[2 ^ R] v.val := by
  have hwork : crewActiveWork (pointerJumpSchedule n R) = n * R := by
    simp [crewActiveWork, crewStageWork, pointerJumpSchedule, boruvkaPointerJumpStage,
      Nat.mul_comm]
  refine ⟨hwork, fun v => ?_⟩
  have hfold : ∀ (ts : List (Fin R)) (m : ℕ → ℕ), (∀ x < n, m x < n) →
      (∀ x < n, (ts.foldl (fun acc _ => crewStageMem (boruvkaPointerJumpStage n) acc) m) x =
        m^[2 ^ ts.length] x) := by
    intro ts
    induction ts with
    | nil => intro m _ x _; simp
    | cons _ ts ih =>
      intro m hm x hx
      rw [List.foldl_cons, List.length_cons]
      have hm1 : ∀ y < n, crewStageMem (boruvkaPointerJumpStage n) m y < n := fun y hy => by
        rw [crewStageMem_pointerJump hm hy]
        exact hm (m y) (hm y hy)
      have hstep : ∀ y < n, crewStageMem (boruvkaPointerJumpStage n) m y = m^[2] y :=
        fun y hy => crewStageMem_pointerJump hm hy
      rw [ih _ hm1 x hx]
      have hiter : ∀ k y, y < n →
          (crewStageMem (boruvkaPointerJumpStage n) m)^[k] y = m^[2 * k] y := by
        intro k
        induction k with
        | zero => intro y _; simp
        | succ k ihk =>
          intro y hy
          rw [Function.iterate_succ_apply, hstep y hy, ihk (m^[2] y) (hm (m y) (hm y hy)),
            ← Function.iterate_add_apply]
          rfl
      rw [hiter (2 ^ ts.length) x hx, pow_succ']
  have := hfold (List.finRange R) mem hdom v.val v.isLt
  simpa only [crewRunMem, pointerJumpSchedule, List.length_finRange] using this

/-- **Intermediate `O(log n)`-round rooted-forest flattening step by parallel pointer-jumping**
(a standard PRAM forest-contraction subroutine, after [ChongHanLam2001]; does not prove
Chong–Han–Lam's `O(log n)`-time `EREW` PRAM optimal MST algorithm, which remains open): if every
vertex in `[0, n)` reaches a root (`mem r = r`) within `n` parent steps, then `Nat.size n` rounds
of `CREW` pointer-jumping map every vertex to its root with work `n * Nat.size n`. -/
theorem pointerJump_converges_in_log_rounds {n : ℕ}
    (mem : ℕ → ℕ) (hdom : ∀ v < n, mem v < n)
    (hroot : ∀ v < n, ∃ k ≤ n, mem (mem^[k] v) = mem^[k] v) :
    crewActiveWork (pointerJumpSchedule n (Nat.size n)) = n * Nat.size n ∧
      ∀ v : Fin n,
        let r := crewRunMem (pointerJumpSchedule n (Nat.size n)) mem v.val
        r < n ∧ mem r = r ∧ ∃ k ≤ n, mem^[k] v.val = r := by
  obtain ⟨hwork, hrun⟩ := crewRunMem_pointerJump_eq_iterate (R := Nat.size n) mem hdom
  refine ⟨hwork, fun v => ?_⟩
  dsimp only
  rw [hrun v]
  obtain ⟨k, hkn, hfix⟩ := hroot v.val v.isLt
  have hge : k ≤ 2 ^ Nat.size n := hkn.trans (Nat.lt_size_self n).le
  have hiter_fix : ∀ d, mem^[k + d] v.val = mem^[k] v.val := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply', ih, hfix]
  have heq : mem^[2 ^ Nat.size n] v.val = mem^[k] v.val := by
    rw [show 2 ^ Nat.size n = k + (2 ^ Nat.size n - k) by omega]
    exact hiter_fix _
  have hlt_iter : ∀ j, mem^[j] v.val < n := by
    intro j
    induction j with
    | zero => exact v.isLt
    | succ j ih => rw [Function.iterate_succ_apply']; exact hdom _ ih
  rw [heq]
  exact ⟨hlt_iter k, hfix, k, hkn, rfl⟩

/-! ### Part 4: Static-Addressing 1-Bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` Compilation -/

/-- Schedule index `(inputLen, stage, proc)` addressing processor `proc` at synchronous stage
`stage` on input length `inputLen` of a `UniformBoolCREWFamily`. -/
structure CREWIndex where
  /-- Input bitstring length `n`. -/
  inputLen : ℕ
  /-- Zero-based synchronous stage index `t`. -/
  stage : ℕ
  /-- Zero-based processor index `p`. -/
  proc : ℕ
deriving DecidableEq

/-- Binary encoding of `CREWIndex` as framed `inputLen`, framed `stage`, and `proc`. -/
enc_structure encCREWIndex : CREWIndex where
  inputLen : encNat,
  stage : encNat,
  proc : encNat

/-- `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule family with
`O((log₂ n)^k)` stages and runtime conditional writes. Memory cells hold 1 bit and all four
addresses `(condCell, writeCell, arg1, arg2)` are statically fixed functions of `(n, t, p)` (no
indirect read/write, multi-bit word arithmetic, or local processor state). Each processor
`p < numProcs n` in stage `t < numStages n` evaluates a De Morgan gate `valOp` on memory cells
`(arg1, arg2)`, fires iff `active` holds and `mem[condCell] = true`, and writes to `writeCell`
under pairwise `DisjointWrites`. -/
structure UniformBoolCREWFamily (k : ℕ) where
  /-- Number of shared 1-bit memory cells for input length `n` (at least `max n 1`). -/
  memCells : ℕ → ℕ
  /-- Number of processors for input length `n` (at least `1`). -/
  numProcs : ℕ → ℕ
  /-- Number of synchronous stages for input length `n`. -/
  numStages : ℕ → ℕ
  /-- Output memory cell read after `numStages n` stages. -/
  outCell : ℕ → ℕ
  /-- Static processor activation flag at `(n, t, p)`. -/
  active : ℕ → ℕ → ℕ → Bool
  /-- Runtime guard memory cell checked by processor `p` in stage `t`. -/
  condCell : ℕ → ℕ → ℕ → ℕ
  /-- Target memory cell written by processor `p` in stage `t`. -/
  writeCell : ℕ → ℕ → ℕ → ℕ
  /-- Boolean gate evaluated by processor `p` in stage `t`. -/
  valOp : ℕ → ℕ → ℕ → Op
  /-- First input memory cell for `valOp`. -/
  arg1 : ℕ → ℕ → ℕ → ℕ
  /-- Second input memory cell for `valOp`. -/
  arg2 : ℕ → ℕ → ℕ → ℕ
  /-- Initial input fits in shared memory and memory is nonempty. -/
  memCells_ge : ∀ n, max n 1 ≤ memCells n
  /-- At least one processor exists. -/
  numProcs_pos : ∀ n, 1 ≤ numProcs n
  /-- Output cell lies within shared memory. -/
  outCell_lt : ∀ n, outCell n < memCells n
  /-- Guard, target, and operand cells lie within shared memory. -/
  cells_lt : ∀ n t p, t < numStages n → p < numProcs n →
    condCell n t p < memCells n ∧ writeCell n t p < memCells n ∧
      arg1 n t p < memCells n ∧ arg2 n t p < memCells n
  /-- Stage depth bound `numStages n ≤ c_T * (Nat.log 2 n + 1) ^ k`. -/
  stageConst : ℕ
  numStages_le : ∀ n, numStages n ≤ stageConst * (Nat.log 2 n + 1) ^ k
  /-- Polynomial shared-memory and processor bounds. -/
  poly_memCells : PolynomiallyBounded memCells
  poly_numProcs : PolynomiallyBounded numProcs
  /-- Linear-workspace (`L`-uniform) description of all geometry and per-processor schedules. -/
  inSpace_memCells : ComputableInSpace memCells encNat encNat (fun n => (encNat n).length)
  inSpace_numProcs : ComputableInSpace numProcs encNat encNat (fun n => (encNat n).length)
  inSpace_numStages : ComputableInSpace numStages encNat encNat (fun n => (encNat n).length)
  inSpace_outCell : ComputableInSpace outCell encNat encNat (fun n => (encNat n).length)
  inSpace_active : ComputableInSpace
    (fun s : CREWIndex => active s.inputLen s.stage s.proc)
    encCREWIndex encBool (fun s => (encCREWIndex s).length)
  inSpace_condCell : ComputableInSpace
    (fun s : CREWIndex => condCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_writeCell : ComputableInSpace
    (fun s : CREWIndex => writeCell s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_valOp : ComputableInSpace
    (fun s : CREWIndex => valOp s.inputLen s.stage s.proc)
    encCREWIndex encOp (fun s => (encCREWIndex s).length)
  inSpace_arg1 : ComputableInSpace
    (fun s : CREWIndex => arg1 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)
  inSpace_arg2 : ComputableInSpace
    (fun s : CREWIndex => arg2 s.inputLen s.stage s.proc)
    encCREWIndex encNat (fun s => (encCREWIndex s).length)

/-- Evaluate a single De Morgan operation on two Boolean operand values. -/
@[expose] def evalBoolOp (op : Op) (b₁ b₂ : Bool) : Bool :=
  match op with
  | .const c => c
  | .not => !b₁
  | .and => b₁ && b₂
  | .or => b₁ || b₂

/-- Synchronous Boolean `CREW` memory state after `t` stages on input `x : BitString n`. -/
@[expose] def UniformBoolCREWFamily.evalMem {k : ℕ} (F : UniformBoolCREWFamily k)
    {n : ℕ} (x : BitString n) : ℕ → ℕ → Bool
  | 0, a => if h : a < n then x ⟨a, h⟩ else false
  | t + 1, a =>
    let prev := F.evalMem x t
    let writer? := (List.range (F.numProcs n)).find? fun p =>
      F.active n t p && prev (F.condCell n t p) && decide (F.writeCell n t p = a)
    match writer? with
    | some p => evalBoolOp (F.valOp n t p) (prev (F.arg1 n t p)) (prev (F.arg2 n t p))
    | none => prev a

/-- Pairwise write-conflict-free (`CREW`) predicate on all reachable runs of `F`: in every stage
`t < F.numStages n`, at most one firing processor targets any memory cell `a`. -/
@[expose] def UniformBoolCREWFamily.DisjointWrites {k : ℕ} (F : UniformBoolCREWFamily k) : Prop :=
  ∀ (n : ℕ) (x : BitString n) (t : ℕ), t < F.numStages n →
    ∀ p₁ p₂, p₁ < F.numProcs n → p₂ < F.numProcs n →
      F.active n t p₁ = true → F.evalMem x t (F.condCell n t p₁) = true →
      F.active n t p₂ = true → F.evalMem x t (F.condCell n t p₂) = true →
      F.writeCell n t p₁ = F.writeCell n t p₂ → p₁ = p₂

/-- Language decided by `F : UniformBoolCREWFamily k`. -/
@[expose] def UniformBoolCREWFamily.language {k : ℕ}
    (F : UniformBoolCREWFamily k) : Language Bool :=
  {w | F.evalMem (fun i : Fin w.length => w[i.val])
      (F.numStages w.length) (F.outCell w.length) = true}

section StockmeyerVishkin

open Cslib.Circuits.Boolean.MatrixSquaring Cslib.Complexity.CircuitValue
open _root_.Turing.MultiTapeTM.ComputableInSpace

private def crewOpGate (op : Op) (w₁ w₂ : ℕ) : Op × List ℕ :=
  match op with
  | .const c => (.const c, [])
  | .not => (.not, [w₁])
  | .and => (.and, [w₁, w₂])
  | .or => (.or, [w₁, w₂])

private def svCellBlock (P : ℕ) : ℕ :=
  2 * treeSize P + 3

private def svStageSize (M P : ℕ) : ℕ :=
  2 * P + M * svCellBlock P

private def svNumGates (M P T : ℕ) : ℕ :=
  M + T * svStageSize M P

private def svMemGateIdx (M P t a : ℕ) : ℕ :=
  if t = 0 then a
  else M + (t - 1) * svStageSize M P + 2 * P + a * svCellBlock P + (2 * treeSize P + 2)

private def svMemWire (n M P t a : ℕ) : ℕ :=
  n + svMemGateIdx M P t a

private def svFireWire (n M P t p : ℕ) : ℕ :=
  n + (M + t * svStageSize M P + p)

private def svValWire (n M P t p : ℕ) : ℕ :=
  n + (M + t * svStageSize M P + P + p)

private def svGateCode {k : ℕ} (F : UniformBoolCREWFamily k) (n i : ℕ) : Op × List ℕ :=
  let M := F.memCells n
  let P := F.numProcs n
  let L := leafCount P
  let ts := treeSize P
  let cb := svCellBlock P
  let ss := svStageSize M P
  if i < M then
    if i < n then (.or, [i, i]) else (.const false, [])
  else
    let i' := i - M
    let t := i' / ss
    let r := i' % ss
    let stageBase := M + t * ss
    if r < P then
      if F.active n t r then
        let cw := svMemWire n M P t (F.condCell n t r)
        (.or, [cw, cw])
      else (.const false, [])
    else if r < 2 * P then
      let p := r - P
      crewOpGate (F.valOp n t p)
        (svMemWire n M P t (F.arg1 n t p)) (svMemWire n M P t (F.arg2 n t p))
    else
      let u := r - 2 * P
      let a := u / cb
      let j := u % cb
      let cellBase := stageBase + 2 * P + a * cb
      if j < ts then
        if j < L then
          if j < P then
            if F.writeCell n t j = a then
              let fw := svFireWire n M P t j
              (.or, [fw, fw])
            else (.const false, [])
          else (.const false, [])
        else
          let m := j - L
          (.or, [n + cellBase + 2 * m, n + cellBase + 2 * m + 1])
      else if j < 2 * ts then
        let j' := j - ts
        if j' < L then
          if j' < P then
            if F.writeCell n t j' = a then
              (.and, [svFireWire n M P t j', svValWire n M P t j'])
            else (.const false, [])
          else (.const false, [])
        else
          let m := j' - L
          (.or, [n + cellBase + ts + 2 * m, n + cellBase + ts + 2 * m + 1])
      else if j = 2 * ts then
        (.not, [n + cellBase + (ts - 1)])
      else if j = 2 * ts + 1 then
        (.and, [n + cellBase + 2 * ts, svMemWire n M P t a])
      else
        (.or, [n + cellBase + (2 * ts - 1), n + cellBase + (2 * ts + 1)])

private def svGates {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) : List (Op × List ℕ) :=
  (List.range (svNumGates (F.memCells n) (F.numProcs n) (F.numStages n))).map (svGateCode F n)

private theorem svMemGateIdx_lt_stageBase {M P t a : ℕ} (ha : a < M) :
    svMemGateIdx M P t a < M + t * svStageSize M P := by
  dsimp only [svMemGateIdx]
  split_ifs with ht
  · subst ht; omega
  · have ht1 : 1 ≤ t := by omega
    have hmul : (t - 1) * svStageSize M P + svStageSize M P = t * svStageSize M P := by
      calc (t - 1) * svStageSize M P + svStageSize M P
          = (t - 1 + 1) * svStageSize M P := by ring
        _ = t * svStageSize M P := by rw [Nat.sub_add_cancel ht1]
    have ha1 : (a + 1) * svCellBlock P ≤ M * svCellBlock P :=
      Nat.mul_le_mul_right _ ha
    dsimp only [svStageSize, svCellBlock] at hmul ha1 ⊢
    rw [Nat.succ_mul] at ha1
    omega

private theorem svMemGateIdx_lt_numGates {M P T t a : ℕ} (ht : t ≤ T) (ha : a < M) :
    svMemGateIdx M P t a < svNumGates M P T :=
  (svMemGateIdx_lt_stageBase ha).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) M)

private theorem svStageSize_pos {M P : ℕ} (hP : 1 ≤ P) : 0 < svStageSize M P := by
  dsimp only [svStageSize]; omega

private theorem svCellBlock_pos (P : ℕ) : 0 < svCellBlock P := by
  dsimp only [svCellBlock]; omega

private theorem two_le_leafCount {P : ℕ} (hP : 1 ≤ P) : 2 ≤ leafCount P := by
  have : P < leafCount P := Nat.lt_size_self P
  omega

private theorem treeSize_pos_sv {P : ℕ} (hP : 1 ≤ P) : 1 ≤ treeSize P := by
  have := two_le_leafCount hP
  dsimp only [treeSize]; omega

private theorem svCellGate_wf {k : ℕ} (F : UniformBoolCREWFamily k) {n i t a j : ℕ}
    (ha_lt : a < F.memCells n) (hj_lt : j < svCellBlock (F.numProcs n))
    (hi_cell : i = F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) +
      2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j) :
    let M := F.memCells n
    let P := F.numProcs n
    let L := leafCount P
    let ts := treeSize P
    let cellBase := M + t * svStageSize M P + 2 * P + a * svCellBlock P
    let g : Op × List ℕ :=
      if j < ts then
        if j < L then
          if j < P then
            if F.writeCell n t j = a then (.or, [svFireWire n M P t j, svFireWire n M P t j])
            else (.const false, [])
          else (.const false, [])
        else (.or, [n + cellBase + 2 * (j - L), n + cellBase + 2 * (j - L) + 1])
      else if j < 2 * ts then
        let j' := j - ts
        if j' < L then
          if j' < P then
            if F.writeCell n t j' = a then (.and, [svFireWire n M P t j', svValWire n M P t j'])
            else (.const false, [])
          else (.const false, [])
        else (.or, [n + cellBase + ts + 2 * (j' - L), n + cellBase + ts + 2 * (j' - L) + 1])
      else if j = 2 * ts then (.not, [n + cellBase + (ts - 1)])
      else if j = 2 * ts + 1 then (.and, [n + cellBase + 2 * ts, svMemWire n M P t a])
      else (.or, [n + cellBase + (2 * ts - 1), n + cellBase + (2 * ts + 1)])
    g.snd.length = signature.Arity g.fst ∧ ∀ w ∈ g.snd, w < n + i := by
  intro M P L ts cellBase
  have ha_lt' : a < M := ha_lt
  have hj_lt' : j < svCellBlock P := hj_lt
  have hi_eq : i = cellBase + j := hi_cell
  have hP : 1 ≤ P := F.numProcs_pos n
  have hL2 : 2 ≤ L := two_le_leafCount hP
  have hts : 1 ≤ ts := treeSize_pos_sv hP
  have hheap_wf (base j' : ℕ) (hbase : base + j' = n + i) (hj' : j' < ts)
      {gActive : Op × List ℕ}
      (hactive : j' < P → gActive.snd.length = signature.Arity gActive.fst ∧
        ∀ w ∈ gActive.snd, w < n + i) :
      let g := if j' < L then
          if j' < P then
            if F.writeCell n t j' = a then gActive else (.const false, [])
          else (.const false, [])
        else (.or, [base + 2 * (j' - L), base + 2 * (j' - L) + 1])
      g.snd.length = signature.Arity g.fst ∧ ∀ w ∈ g.snd, w < n + i := by
    dsimp only
    by_cases hjL : j' < L
    · rw [ite_eq_left hjL]
      by_cases hjP : j' < P
      · rw [ite_eq_left hjP]
        split_ifs
        · exact hactive hjP
        · exact ⟨rfl, fun _ h => by cases h⟩
      · rw [ite_eq_right hjP]
        exact ⟨rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right hjL]
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hts_def : ts = 2 * L - 1 := rfl
      rcases hw with rfl | rfl <;> omega
  dsimp only
  by_cases hj1 : j < ts
  · rw [ite_eq_left hj1]
    exact hheap_wf (n + cellBase) j (by omega) hj1 fun hjP => by
      refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only [svFireWire] <;> omega
  · rw [ite_eq_right hj1]
    by_cases hj2 : j < 2 * ts
    · rw [ite_eq_left hj2]
      exact hheap_wf (n + cellBase + ts) (j - ts) (by omega) (by omega) fun hjP => by
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> dsimp only [svFireWire, svValWire] <;> omega
    · rw [ite_eq_right hj2]
      by_cases hj3 : j = 2 * ts
      · rw [ite_eq_left hj3]
        refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_singleton] at hw
        subst hw
        omega
      · rw [ite_eq_right hj3]
        by_cases hj4 : j = 2 * ts + 1
        · rw [ite_eq_left hj4]
          refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have hma := svMemGateIdx_lt_stageBase (P := P) (t := t) ha_lt'
          rcases hw with rfl | rfl
          · omega
          · dsimp only [svMemWire]
            omega
        · rw [ite_eq_right hj4]
          refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have hcb_def : svCellBlock P = 2 * ts + 3 := rfl
          rcases hw with rfl | rfl <;> omega

private theorem isCodeFrom_svGates {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    Program.IsCodeFrom signature n 0 (svGates F n) := by
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [svGates, List.length_map, List.length_range] at hi
  simp only [svGates, List.getElem_map, List.getElem_range, Nat.add_zero]
  dsimp only [svGateCode]
  set M := F.memCells n
  set P := F.numProcs n
  set T := F.numStages n
  have hP : 1 ≤ P := F.numProcs_pos n
  have hss_pos : 0 < svStageSize M P := svStageSize_pos hP
  have hcb_pos : 0 < svCellBlock P := svCellBlock_pos P
  by_cases hiM : i < M
  · rw [ite_eq_left hiM]
    split_ifs with hin
    · refine ⟨rfl, fun w hw => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
    · exact ⟨rfl, fun _ h => by cases h⟩
  · rw [ite_eq_right hiM]
    set i' := i - M
    set t := i' / svStageSize M P
    set r := i' % svStageSize M P
    have hi_decomp : i = M + t * svStageSize M P + r := by
      have hdiv : t * svStageSize M P + r = i' := by
        simpa only [Nat.mul_comm] using Nat.div_add_mod i' (svStageSize M P)
      omega
    have ht_lt : t < T := by
      have hi' : i' < T * svStageSize M P := by
        dsimp only [svNumGates] at hi
        omega
      exact (Nat.div_lt_iff_lt_mul hss_pos).mpr hi'
    have hr_lt : r < svStageSize M P := Nat.mod_lt i' hss_pos
    have hbase_le : M + t * svStageSize M P ≤ i := by omega
    by_cases hrP : r < P
    · rw [ite_eq_left hrP]
      split_ifs with hact
      · refine ⟨rfl, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hcw := (F.cells_lt n t r ht_lt hrP).1
        have hlt := svMemGateIdx_lt_stageBase (P := P) (t := t) hcw
        rcases hw with rfl | rfl <;>
          exact Nat.add_lt_add_left (hlt.trans_le hbase_le) n
      · exact ⟨rfl, fun _ h => by cases h⟩
    · rw [ite_eq_right hrP]
      by_cases hr2P : r < 2 * P
      · rw [ite_eq_left hr2P]
        set p := r - P
        have hp_lt : p < P := by omega
        have h1 := svMemGateIdx_lt_stageBase (P := P) (t := t) (F.cells_lt n t p ht_lt hp_lt).2.2.1
        have h2 := svMemGateIdx_lt_stageBase (P := P) (t := t) (F.cells_lt n t p ht_lt hp_lt).2.2.2
        cases F.valOp n t p <;> simp only [crewOpGate]
        · exact ⟨rfl, fun _ h => by cases h⟩
        · refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_singleton] at hw
          subst hw
          exact Nat.add_lt_add_left (h1.trans_le hbase_le) n
        · refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact Nat.add_lt_add_left (h1.trans_le hbase_le) n
          · exact Nat.add_lt_add_left (h2.trans_le hbase_le) n
        · refine ⟨rfl, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact Nat.add_lt_add_left (h1.trans_le hbase_le) n
          · exact Nat.add_lt_add_left (h2.trans_le hbase_le) n
      · rw [ite_eq_right hr2P]
        set u := r - 2 * P
        set a := u / svCellBlock P
        set j := u % svCellBlock P
        have hu_decomp : u = a * svCellBlock P + j := by
          have hdiv := Nat.div_add_mod u (svCellBlock P)
          rw [Nat.mul_comm] at hdiv
          exact hdiv.symm
        have ha_lt : a < M := by
          have hu_lt : u < M * svCellBlock P := by
            dsimp only [svStageSize] at hr_lt
            omega
          exact (Nat.div_lt_iff_lt_mul hcb_pos).mpr hu_lt
        exact svCellGate_wf F ha_lt (Nat.mod_lt u hcb_pos) (show i = M + t * svStageSize M P +
          2 * P + a * svCellBlock P + j by omega)

private def svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) : Circuit signature n 1 :=
  (Circuit.ofCode n 1 (svGates F n,
    [svMemWire n (F.memCells n) (F.numProcs n) (F.numStages n) (F.outCell n)])).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_svGates F n, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [svGates, List.length_map, List.length_range, svMemWire]
    exact Nat.add_lt_add_left (svMemGateIdx_lt_numGates le_rfl (F.outCell_lt n)) n

private theorem code_svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) (n : ℕ) :
    (svCircuit F n).code =
      (svGates F n,
        [svMemWire n (F.memCells n) (F.numProcs n) (F.numStages n) (F.outCell n)]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem svGateCode_stage0 {k : ℕ} (F : UniformBoolCREWFamily k) {n a : ℕ}
    (ha : a < F.memCells n) :
    svGateCode F n a = if a < n then (.or, [a, a]) else (.const false, []) := by
  dsimp only [svGateCode]; rw [ite_eq_left ha]

private theorem svGateCode_fire {k : ℕ} (F : UniformBoolCREWFamily k) {n t p : ℕ}
    (hp : p < F.numProcs n) :
    svGateCode F n (F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) + p) =
      if F.active n t p then
        let cw := svMemWire n (F.memCells n) (F.numProcs n) t (F.condCell n t p)
        (.or, [cw, cw])
      else (.const false, []) := by
  have hss : p < svStageSize (F.memCells n) (F.numProcs n) := by dsimp only [svStageSize]; omega
  have hsub : F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) + p - F.memCells n =
      t * svStageSize (F.memCells n) (F.numProcs n) + p := by omega
  have hdiv : (t * svStageSize (F.memCells n) (F.numProcs n) + p) /
      svStageSize (F.memCells n) (F.numProcs n) = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hss, Nat.add_zero]
  have hmod : (t * svStageSize (F.memCells n) (F.numProcs n) + p) %
      svStageSize (F.memCells n) (F.numProcs n) = p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hss]
  dsimp only [svGateCode]
  rw [ite_eq_right (by omega : ¬ F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) + p <
    F.memCells n), hsub, hdiv, hmod, ite_eq_left hp]

private theorem svGateCode_val {k : ℕ} (F : UniformBoolCREWFamily k) {n t p : ℕ}
    (hp : p < F.numProcs n) :
    svGateCode F n (F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) + F.numProcs n + p)
      = crewOpGate (F.valOp n t p)
          (svMemWire n (F.memCells n) (F.numProcs n) t (F.arg1 n t p))
          (svMemWire n (F.memCells n) (F.numProcs n) t (F.arg2 n t p)) := by
  have hss : F.numProcs n + p < svStageSize (F.memCells n) (F.numProcs n) := by
    dsimp only [svStageSize]; omega
  have hsub : F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) + F.numProcs n + p -
      F.memCells n = t * svStageSize (F.memCells n) (F.numProcs n) + (F.numProcs n + p) := by omega
  have hdiv : (t * svStageSize (F.memCells n) (F.numProcs n) + (F.numProcs n + p)) /
      svStageSize (F.memCells n) (F.numProcs n) = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hss, Nat.add_zero]
  have hmod : (t * svStageSize (F.memCells n) (F.numProcs n) + (F.numProcs n + p)) %
      svStageSize (F.memCells n) (F.numProcs n) = F.numProcs n + p := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hss]
  dsimp only [svGateCode]
  rw [ite_eq_right (by omega : ¬ F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) +
    F.numProcs n + p < F.memCells n), hsub, hdiv, hmod,
    ite_eq_right (by omega : ¬ F.numProcs n + p < F.numProcs n),
    ite_eq_left (by omega : F.numProcs n + p < 2 * F.numProcs n), Nat.add_sub_cancel_left]

private theorem svGateCode_cell {k : ℕ} (F : UniformBoolCREWFamily k) {n t a j : ℕ}
    (ha : a < F.memCells n) (hj : j < svCellBlock (F.numProcs n)) :
    let M := F.memCells n
    let P := F.numProcs n
    let L := leafCount P
    let ts := treeSize P
    let cb := svCellBlock P
    let cellBase := M + t * svStageSize M P + 2 * P + a * cb
    svGateCode F n (cellBase + j) =
      if j < ts then
        if j < L then
          if j < P then
            if F.writeCell n t j = a then
              let fw := svFireWire n M P t j
              (.or, [fw, fw])
            else (.const false, [])
          else (.const false, [])
        else
          let m := j - L
          (.or, [n + cellBase + 2 * m, n + cellBase + 2 * m + 1])
      else if j < 2 * ts then
        let j' := j - ts
        if j' < L then
          if j' < P then
            if F.writeCell n t j' = a then
              (.and, [svFireWire n M P t j', svValWire n M P t j'])
            else (.const false, [])
          else (.const false, [])
        else
          let m := j' - L
          (.or, [n + cellBase + ts + 2 * m, n + cellBase + ts + 2 * m + 1])
      else if j = 2 * ts then
        (.not, [n + cellBase + (ts - 1)])
      else if j = 2 * ts + 1 then
        (.and, [n + cellBase + 2 * ts, svMemWire n M P t a])
      else
        (.or, [n + cellBase + (2 * ts - 1), n + cellBase + (2 * ts + 1)]) := by
  intro M P L ts cb cellBase
  have hcb_pos : 0 < svCellBlock (F.numProcs n) := svCellBlock_pos (F.numProcs n)
  have hu_lt : a * svCellBlock (F.numProcs n) + j <
      F.memCells n * svCellBlock (F.numProcs n) := by
    have h1 : (a + 1) * svCellBlock (F.numProcs n) ≤
        F.memCells n * svCellBlock (F.numProcs n) :=
      Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at h1; omega
  have hr_lt : 2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j <
      svStageSize (F.memCells n) (F.numProcs n) := by
    dsimp only [svStageSize]; omega
  have hsub : cellBase + j - F.memCells n =
      t * svStageSize (F.memCells n) (F.numProcs n) +
        (2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j) := by
    dsimp only [cellBase, M, P, cb]; omega
  have hdiv : (t * svStageSize (F.memCells n) (F.numProcs n) +
      (2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j)) /
      svStageSize (F.memCells n) (F.numProcs n) = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hmod : (t * svStageSize (F.memCells n) (F.numProcs n) +
      (2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j)) %
      svStageSize (F.memCells n) (F.numProcs n) =
      2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hu_sub : 2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j - 2 * F.numProcs n =
      a * svCellBlock (F.numProcs n) + j := by omega
  have ha_div : (a * svCellBlock (F.numProcs n) + j) / svCellBlock (F.numProcs n) = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hcb_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hj_mod : (a * svCellBlock (F.numProcs n) + j) % svCellBlock (F.numProcs n) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  dsimp only [svGateCode]
  rw [ite_eq_right (by dsimp only [cellBase, M]; omega), hsub, hdiv, hmod,
    ite_eq_right (by omega : ¬ 2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j <
      F.numProcs n),
    ite_eq_right (by omega : ¬ 2 * F.numProcs n + a * svCellBlock (F.numProcs n) + j <
      2 * F.numProcs n),
    hu_sub, ha_div, hj_mod]

private def svHeapIdx (P lvl q : ℕ) : ℕ :=
  2 * leafCount P - 2 ^ (roundCount P - lvl + 1) + q

private theorem svHeapIdx_zero (P q : ℕ) : svHeapIdx P 0 q = q := by
  dsimp only [svHeapIdx, leafCount]
  rw [Nat.sub_zero, pow_succ']
  omega

private theorem svHeapIdx_top {P : ℕ} (hP : 1 ≤ P) :
    svHeapIdx P (roundCount P) 0 = treeSize P - 1 := by
  have := two_le_leafCount hP
  dsimp only [svHeapIdx, treeSize]
  rw [Nat.sub_self, Nat.zero_add, pow_one, Nat.add_zero]
  omega

private theorem svHeapIdx_succ_ge {P lvl q : ℕ} (hlvl : lvl + 1 ≤ roundCount P) :
    ¬ svHeapIdx P (lvl + 1) q < leafCount P := by
  have hle : 2 ^ (roundCount P - (lvl + 1) + 1) ≤ leafCount P :=
    Nat.pow_le_pow_right two_pos (by omega)
  dsimp only [svHeapIdx]
  omega

private theorem svHeapIdx_succ_lt {P lvl q : ℕ} (hP : 1 ≤ P)
    (hlvl : lvl + 1 ≤ roundCount P) (hq : q < 2 ^ (roundCount P - (lvl + 1))) :
    svHeapIdx P (lvl + 1) q < treeSize P := by
  have hle : 2 * 2 ^ (roundCount P - (lvl + 1)) ≤ leafCount P := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  have h2P := two_le_leafCount hP
  rw [svHeapIdx, treeSize, pow_succ']
  omega

private theorem two_mul_svHeapIdx_sub {P lvl q : ℕ} (hlvl : lvl + 1 ≤ roundCount P) :
    2 * (svHeapIdx P (lvl + 1) q - leafCount P) = svHeapIdx P lvl (2 * q) := by
  have hle : 2 ^ (roundCount P - (lvl + 1) + 1) ≤ leafCount P :=
    Nat.pow_le_pow_right two_pos (by omega)
  rw [svHeapIdx, svHeapIdx,
    show roundCount P - lvl + 1 = (roundCount P - (lvl + 1) + 1) + 1 by omega, pow_succ']
  omega

private theorem svHeapOrTree_eval_iff {ev : List Bool} {P base : ℕ} {Q : ℕ → Prop}
    (hleaf : ∀ q < leafCount P, ev.getD (base + q) false = true ↔ q < P ∧ Q q)
    (hnode : ∀ lvl q, lvl + 1 ≤ roundCount P → q < 2 ^ (roundCount P - (lvl + 1)) →
      ev.getD (base + svHeapIdx P (lvl + 1) q) false =
        (ev.getD (base + svHeapIdx P lvl (2 * q)) false ||
          ev.getD (base + svHeapIdx P lvl (2 * q + 1)) false)) :
    ∀ lvl ≤ roundCount P, ∀ q < 2 ^ (roundCount P - lvl),
      ev.getD (base + svHeapIdx P lvl q) false = true ↔
        ∃ p < P, q * 2 ^ lvl ≤ p ∧ p < (q + 1) * 2 ^ lvl ∧ Q p := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro q hq
    have hqL : q < leafCount P := by simpa only [Nat.sub_zero, leafCount] using hq
    rw [svHeapIdx_zero, hleaf q hqL]
    constructor
    · rintro ⟨hqP, hQ⟩; exact ⟨q, hqP, by simp, by simp, hQ⟩
    · rintro ⟨p, hpP, hp1, hp2, hQ⟩
      have hpq : p = q := by simp at hp1 hp2; omega
      exact hpq ▸ ⟨hpP, hQ⟩
  | succ lvl ihlvl =>
    intro q hq
    have hq_bound : 2 * q + 1 < 2 ^ (roundCount P - lvl) := by
      have : 2 ^ (roundCount P - lvl) = 2 * 2 ^ (roundCount P - (lvl + 1)) := by
        rw [show roundCount P - lvl = roundCount P - (lvl + 1) + 1 by omega, pow_succ']
      omega
    rw [hnode lvl q hlvl hq, Bool.or_eq_true,
      ihlvl (by omega) (2 * q) (by omega), ihlvl (by omega) (2 * q + 1) hq_bound]
    have hmulA : (2 * q) * 2 ^ lvl = q * (2 * 2 ^ lvl) := by ring
    have hmulB : (2 * q + 1 + 1) * 2 ^ lvl = (q + 1) * (2 * 2 ^ lvl) := by ring
    constructor
    · rintro (⟨p, hpP, h1, h2, hr⟩ | ⟨p, hpP, h1, h2, hr⟩)
      · exact ⟨p, hpP, by rw [pow_succ']; linarith, by rw [pow_succ']; linarith, hr⟩
      · exact ⟨p, hpP, by rw [pow_succ']; linarith, by rw [pow_succ']; linarith, hr⟩
    · rintro ⟨p, hpP, h1, h2, hr⟩
      rw [pow_succ'] at h1 h2
      by_cases hmid : p < (2 * q + 1) * 2 ^ lvl
      · exact Or.inl ⟨p, hpP, by linarith, hmid, hr⟩
      · exact Or.inr ⟨p, hpP, by linarith, by linarith, hr⟩

private theorem svHeapOrTree_depth_le {dp : List ℕ} {P base D : ℕ}
    (hleaf : ∀ j < leafCount P, dp.getD (base + j) 0 ≤ D)
    (hnode : ∀ j, leafCount P ≤ j → j < treeSize P →
      dp.getD (base + j) 0 =
        max (dp.getD (base + 2 * (j - leafCount P)) 0)
            (dp.getD (base + (2 * (j - leafCount P) + 1)) 0) + 1) :
    ∀ lvl ≤ roundCount P, ∀ j < 2 * leafCount P - 2 ^ (roundCount P - lvl),
      dp.getD (base + j) 0 ≤ D + lvl := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    intro j hj
    have hjL : j < leafCount P := by
      have hpow : 2 ^ (roundCount P - 0) = leafCount P := by rw [Nat.sub_zero]; rfl
      omega
    exact hleaf j hjL
  | succ lvl ihlvl =>
    intro j hj
    by_cases hjL : j < leafCount P
    · have hpow : 2 ^ (roundCount P - lvl) ≤ leafCount P :=
        Nat.pow_le_pow_right two_pos (Nat.sub_le _ lvl)
      exact (ihlvl (by omega) j (by omega)).trans (Nat.le_succ _)
    · have hpow_pos : 1 ≤ 2 ^ (roundCount P - (lvl + 1)) := Nat.one_le_two_pow
      have hj_ts : j < treeSize P := by dsimp only [treeSize]; omega
      rw [hnode j (by omega) hj_ts]
      have hsub_pow : 2 ^ (roundCount P - lvl) = 2 * 2 ^ (roundCount P - (lvl + 1)) := by
        rw [show roundCount P - lvl = roundCount P - (lvl + 1) + 1 by omega, pow_succ']
      have hc1 := ihlvl (by omega) (2 * (j - leafCount P)) (by omega)
      have hc2 := ihlvl (by omega) (2 * (j - leafCount P) + 1) (by omega)
      omega

private theorem svGates_getElem? {k : ℕ} (F : UniformBoolCREWFamily k) {n idx : ℕ}
    (hi : idx < svNumGates (F.memCells n) (F.numProcs n) (F.numStages n)) :
    (svGates F n)[idx]? = some (svGateCode F n idx) := by
  rw [svGates, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem svStage_idx_lt {M P T t off : ℕ} (ht1 : t + 1 ≤ T)
    (hoff : off < svStageSize M P) :
    M + t * svStageSize M P + off < svNumGates M P T := by
  have hmul : (t + 1) * svStageSize M P ≤ T * svStageSize M P := Nat.mul_le_mul_right _ ht1
  rw [Nat.succ_mul] at hmul
  unfold svNumGates
  omega

private theorem svCell_idx_lt {M P T t a j : ℕ} (ht1 : t + 1 ≤ T) (ha : a < M)
    (hj : j < svCellBlock P) :
    M + t * svStageSize M P + 2 * P + a * svCellBlock P + j < svNumGates M P T := by
  have h1 : (a + 1) * svCellBlock P ≤ M * svCellBlock P := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1
  have h2 : 2 * P + a * svCellBlock P + j < svStageSize M P := by
    unfold svStageSize
    omega
  have h3 := svStage_idx_lt (M := M) (P := P) ht1 h2
  omega

private theorem eval_svGates_cellLeaf_iff {P q : ℕ} {cond : Prop} [Decidable cond]
    {ev : List Bool} {gActive : Op × List ℕ} {Q : Prop}
    (hact : q < P → cond →
      (interpretation gActive.fst
        (fun k => gActive.snd[k.val]?.elim false fun w => ev.getD w false) = true ↔ Q)) :
    let g : Op × List ℕ :=
      if q < P then if cond then gActive else (.const false, []) else (.const false, [])
    interpretation g.fst (fun k => g.snd[k.val]?.elim false fun w => ev.getD w false) = true ↔
      q < P ∧ cond ∧ Q := by
  dsimp only
  by_cases hqP : q < P
  · by_cases hcond : cond
    · rw [ite_eq_left hqP, ite_eq_left hcond, hact hqP hcond]
      exact ⟨fun h => ⟨hqP, hcond, h⟩, fun ⟨_, _, h⟩ => h⟩
    · rw [ite_eq_left hqP, ite_eq_right hcond]
      exact ⟨Bool.noConfusion, fun ⟨_, hc, _⟩ => absurd hc hcond⟩
  · rw [ite_eq_right hqP]
    exact ⟨Bool.noConfusion, fun ⟨hq, _⟩ => absurd hq hqP⟩

private theorem eval_svGates_cellOrTree_root {ev : List Bool} {P base : ℕ} {Q : ℕ → Prop}
    (hP : 1 ≤ P)
    (hleaf : ∀ q < leafCount P, ev.getD (base + q) false = true ↔ q < P ∧ Q q)
    (hnode : ∀ j, leafCount P ≤ j → j < treeSize P →
      ev.getD (base + j) false =
        (ev.getD (base + 2 * (j - leafCount P)) false ||
          ev.getD (base + 2 * (j - leafCount P) + 1) false)) :
    ev.getD (base + (treeSize P - 1)) false = true ↔ ∃ p < P, Q p := by
  have htree := svHeapOrTree_eval_iff (ev := ev) (P := P) (base := base) (Q := Q) hleaf
    fun lvl q hlvl hq => by
      have hj_ge : leafCount P ≤ svHeapIdx P (lvl + 1) q :=
        Nat.le_of_not_lt (svHeapIdx_succ_ge hlvl)
      have hj_ts : svHeapIdx P (lvl + 1) q < treeSize P := svHeapIdx_succ_lt hP hlvl hq
      rw [hnode _ hj_ge hj_ts, two_mul_svHeapIdx_sub hlvl,
        show base + svHeapIdx P lvl (2 * q) + 1 = base + svHeapIdx P lvl (2 * q + 1) by
          dsimp only [svHeapIdx]
          omega]
  have htop := htree (roundCount P) le_rfl 0 (by simp)
  rw [svHeapIdx_top hP] at htop
  have hPL : P < leafCount P := Nat.lt_size_self P
  refine htop.trans ⟨fun ⟨p, hpP, _, _, h⟩ => ⟨p, hpP, h⟩, fun ⟨p, hpP, h⟩ => ?_⟩
  refine ⟨p, hpP, by simp, ?_, h⟩
  simpa only [Nat.zero_add, one_mul] using (hpP.trans hPL : p < 2 ^ roundCount P)

private theorem eval_svGates_fire_and_val {k n t : ℕ} (F : UniformBoolCREWFamily k)
    (x : BitString n) (ht_lt : t < F.numStages n)
    (hprev : ∀ a < F.memCells n,
      (evalCode interpretation false (List.ofFn x) (svGates F n)).getD
        (svMemWire n (F.memCells n) (F.numProcs n) t a) false = F.evalMem x t a) :
    let ev := evalCode interpretation false (List.ofFn x) (svGates F n)
    let M := F.memCells n
    let P := F.numProcs n
    (∀ p < P, ev.getD (svFireWire n M P t p) false =
      (F.active n t p && F.evalMem x t (F.condCell n t p))) ∧
    (∀ p < P, ev.getD (svValWire n M P t p) false =
      evalBoolOp (F.valOp n t p)
        (F.evalMem x t (F.arg1 n t p)) (F.evalMem x t (F.arg2 n t p))) := by
  intro ev M P
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (svGates F n) := by
    simpa only [List.length_ofFn] using isCodeFrom_svGates F n
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hidx : M + t * svStageSize M P + p < svNumGates M P (F.numStages n) :=
      svStage_idx_lt ht_lt (by unfold svStageSize; omega)
    have hg := getD_evalCode interpretation false (List.ofFn x) hwf (svGates_getElem? F hidx)
    rw [List.length_ofFn, svGateCode_fire F hp] at hg
    dsimp only [ev, svFireWire]
    rw [hg]
    cases F.active n t p
    · rfl
    · simp only [↓reduceIte, Bool.true_and]
      change (ev.getD (svMemWire n M P t (F.condCell n t p)) false ||
        ev.getD (svMemWire n M P t (F.condCell n t p)) false) = _
      rw [hprev _ (F.cells_lt n t p ht_lt hp).1, Bool.or_self]
  · have hoff : P + p < svStageSize M P := by
      unfold svStageSize
      omega
    have hidx : M + t * svStageSize M P + P + p < svNumGates M P (F.numStages n) := by
      have h := svStage_idx_lt (M := M) (P := P) ht_lt hoff
      omega
    have hg := getD_evalCode interpretation false (List.ofFn x) hwf (svGates_getElem? F hidx)
    rw [List.length_ofFn, svGateCode_val F hp] at hg
    dsimp only [ev, svValWire]
    rw [hg]
    have ha1 := hprev _ (F.cells_lt n t p ht_lt hp).2.2.1
    have ha2 := hprev _ (F.cells_lt n t p ht_lt hp).2.2.2
    cases F.valOp n t p <;> simp only [crewOpGate, evalBoolOp]
    · rfl
    · change (ev.getD (svMemWire n M P t (F.arg1 n t p)) false).not = _
      rw [ha1]
    · change (ev.getD (svMemWire n M P t (F.arg1 n t p)) false &&
        ev.getD (svMemWire n M P t (F.arg2 n t p)) false) = _
      rw [ha1, ha2]
    · change (ev.getD (svMemWire n M P t (F.arg1 n t p)) false ||
        ev.getD (svMemWire n M P t (F.arg2 n t p)) false) = _
      rw [ha1, ha2]

private theorem eval_svGates_cell_gate {k n t a j : ℕ} (F : UniformBoolCREWFamily k)
    (x : BitString n) (ht_lt : t < F.numStages n) (ha : a < F.memCells n)
    (hj : j < svCellBlock (F.numProcs n)) :
    let ev := evalCode interpretation false (List.ofFn x) (svGates F n)
    let cellBase := F.memCells n + t * svStageSize (F.memCells n) (F.numProcs n) +
      2 * F.numProcs n + a * svCellBlock (F.numProcs n)
    ev.getD (n + cellBase + j) false =
      interpretation (svGateCode F n (cellBase + j)).fst
        (fun m => (svGateCode F n (cellBase + j)).snd[m.val]?.elim false fun w =>
          ev.getD w false) := by
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (svGates F n) := by
    simpa only [List.length_ofFn] using isCodeFrom_svGates F n
  have hg := getD_evalCode interpretation false (List.ofFn x) hwf
    (svGates_getElem? F (svCell_idx_lt ht_lt ha hj))
  simpa only [List.length_ofFn, ← Nat.add_assoc] using hg

private theorem eval_svGates_cellTrees {k n t a : ℕ} (F : UniformBoolCREWFamily k)
    (x : BitString n) (ht_lt : t < F.numStages n) (ha : a < F.memCells n)
    (hfire : ∀ p < F.numProcs n,
      (evalCode interpretation false (List.ofFn x) (svGates F n)).getD
        (svFireWire n (F.memCells n) (F.numProcs n) t p) false =
        (F.active n t p && F.evalMem x t (F.condCell n t p)))
    (hval : ∀ p < F.numProcs n,
      (evalCode interpretation false (List.ofFn x) (svGates F n)).getD
        (svValWire n (F.memCells n) (F.numProcs n) t p) false =
        evalBoolOp (F.valOp n t p)
          (F.evalMem x t (F.arg1 n t p)) (F.evalMem x t (F.arg2 n t p))) :
    let ev := evalCode interpretation false (List.ofFn x) (svGates F n)
    let M := F.memCells n
    let P := F.numProcs n
    let ts := treeSize P
    let cellBase := M + t * svStageSize M P + 2 * P + a * svCellBlock P
    (ev.getD (n + cellBase + (ts - 1)) false = true ↔
      ∃ p < P, F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true ∧
        F.writeCell n t p = a) ∧
    (ev.getD (n + cellBase + (2 * ts - 1)) false = true ↔
      ∃ p < P, F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true ∧
        F.writeCell n t p = a ∧
        evalBoolOp (F.valOp n t p)
          (F.evalMem x t (F.arg1 n t p)) (F.evalMem x t (F.arg2 n t p)) = true) := by
  intro ev M P ts cellBase
  have hP : 1 ≤ P := F.numProcs_pos n
  have hL2 : 2 ≤ leafCount P := two_le_leafCount hP
  have hts : 1 ≤ ts := treeSize_pos_sv hP
  have hcell_eval := fun j hj => eval_svGates_cell_gate F x ht_lt ha (j := j) hj
  refine ⟨?_, ?_⟩
  · refine (eval_svGates_cellOrTree_root (ev := ev) (base := n + cellBase)
      (Q := fun p => F.writeCell n t p = a ∧
        F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true) hP ?_ ?_).trans
      ⟨fun ⟨p, hp, hwc, h1, h2⟩ => ⟨p, hp, h1, h2, hwc⟩,
        fun ⟨p, hp, h1, h2, hwc⟩ => ⟨p, hp, hwc, h1, h2⟩⟩
    · intro q hqL
      have hq_ts : q < ts := by
        dsimp only [ts, treeSize]
        omega
      have hq_cb : q < svCellBlock P := by
        dsimp only [svCellBlock]
        omega
      rw [hcell_eval q hq_cb, svGateCode_cell F ha hq_cb, ite_eq_left hq_ts, ite_eq_left hqL]
      exact eval_svGates_cellLeaf_iff fun hqP _ => by
        change (ev.getD (svFireWire n M P t q) false ||
          ev.getD (svFireWire n M P t q) false) = true ↔ _
        rw [Bool.or_self, hfire q hqP, Bool.and_eq_true]
    · intro j hjL hj_ts
      have hj_cb : j < svCellBlock P := by
        dsimp only [svCellBlock]
        omega
      rw [hcell_eval j hj_cb, svGateCode_cell F ha hj_cb, ite_eq_left hj_ts,
        ite_eq_right (Nat.not_lt.mpr hjL)]
      rfl
  · have hroot_eq : n + cellBase + (2 * ts - 1) = n + cellBase + ts + (ts - 1) := by omega
    rw [hroot_eq]
    refine (eval_svGates_cellOrTree_root (ev := ev) (base := n + cellBase + ts)
      (Q := fun p => F.writeCell n t p = a ∧
        (F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true) ∧
        evalBoolOp (F.valOp n t p)
          (F.evalMem x t (F.arg1 n t p)) (F.evalMem x t (F.arg2 n t p)) = true) hP ?_ ?_).trans
      ⟨fun ⟨p, hp, hwc, ⟨h1, h2⟩, h3⟩ => ⟨p, hp, h1, h2, hwc, h3⟩,
        fun ⟨p, hp, h1, h2, hwc, h3⟩ => ⟨p, hp, hwc, ⟨h1, h2⟩, h3⟩⟩
    · intro q hqL
      have hq_cb : ts + q < svCellBlock P := by
        dsimp only [svCellBlock, ts, treeSize]
        omega
      rw [Nat.add_assoc (n + cellBase), hcell_eval (ts + q) hq_cb, svGateCode_cell F ha hq_cb,
        ite_eq_right (by omega : ¬ ts + q < ts),
        ite_eq_left (by dsimp only [ts, treeSize]; omega : ts + q < 2 * ts),
        Nat.add_sub_cancel_left ts q, ite_eq_left hqL]
      exact eval_svGates_cellLeaf_iff fun hqP _ => by
        change (ev.getD (svFireWire n M P t q) false &&
          ev.getD (svValWire n M P t q) false) = true ↔ _
        rw [Bool.and_eq_true, hfire q hqP, hval q hqP, Bool.and_eq_true]
    · intro j hjL hj_ts
      have hj_cb : ts + j < svCellBlock P := by
        dsimp only [svCellBlock]
        omega
      rw [Nat.add_assoc (n + cellBase), hcell_eval (ts + j) hj_cb, svGateCode_cell F ha hj_cb,
        ite_eq_right (by omega : ¬ ts + j < ts), ite_eq_left (by omega : ts + j < 2 * ts),
        Nat.add_sub_cancel_left ts j, ite_eq_right (Nat.not_lt.mpr hjL)]
      rfl

private theorem eval_svGates_stage_step {k n t : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) (x : BitString n) (ht_lt : t < F.numStages n)
    (hprev : ∀ a < F.memCells n,
      (evalCode interpretation false (List.ofFn x) (svGates F n)).getD
        (svMemWire n (F.memCells n) (F.numProcs n) t a) false = F.evalMem x t a)
    {a : ℕ} (ha : a < F.memCells n) :
    (evalCode interpretation false (List.ofFn x) (svGates F n)).getD
      (svMemWire n (F.memCells n) (F.numProcs n) (t + 1) a) false = F.evalMem x (t + 1) a := by
  let ev := evalCode interpretation false (List.ofFn x) (svGates F n)
  set M := F.memCells n
  set P := F.numProcs n
  set ts := treeSize P
  set cb := svCellBlock P
  set cellBase := M + t * svStageSize M P + 2 * P + a * cb
  obtain ⟨hfire, hval⟩ := eval_svGates_fire_and_val F x ht_lt hprev
  obtain ⟨hany_root, hval_root⟩ := eval_svGates_cellTrees F x ht_lt ha hfire hval
  have hcell := fun j hj => eval_svGates_cell_gate F x ht_lt ha (j := j) hj
  have hnot : ev.getD (n + cellBase + 2 * ts) false =
      !(ev.getD (n + cellBase + (ts - 1)) false) := by
    have hj : 2 * ts < cb := by
      dsimp only [cb, svCellBlock]
      omega
    rw [hcell _ hj, svGateCode_cell F ha hj, ite_eq_right (by omega : ¬ 2 * ts < ts),
      ite_eq_right (by omega : ¬ 2 * ts < 2 * ts), ite_eq_left rfl]
    rfl
  have hkeep : ev.getD (n + cellBase + (2 * ts + 1)) false =
      (!(ev.getD (n + cellBase + (ts - 1)) false) && F.evalMem x t a) := by
    have hj : 2 * ts + 1 < cb := by
      dsimp only [cb, svCellBlock]
      omega
    rw [hcell _ hj, svGateCode_cell F ha hj, ite_eq_right (by omega : ¬ 2 * ts + 1 < ts),
      ite_eq_right (by omega : ¬ 2 * ts + 1 < 2 * ts),
      ite_eq_right (by omega : ¬ 2 * ts + 1 = 2 * ts), ite_eq_left rfl]
    change (ev.getD (n + cellBase + 2 * ts) false && ev.getD (svMemWire n M P t a) false) = _
    rw [hnot, hprev a ha]
  have hwire : svMemWire n M P (t + 1) a = n + cellBase + (2 * ts + 2) := by
    dsimp only [svMemWire, svMemGateIdx, cellBase, cb, ts]
    rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    omega
  have hj2 : 2 * ts + 2 < cb := by
    dsimp only [cb, svCellBlock]
    omega
  change ev.getD (svMemWire n M P (t + 1) a) false = _
  rw [hwire, hcell _ hj2, svGateCode_cell F ha hj2,
    ite_eq_right (by omega : ¬ 2 * ts + 2 < ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 < 2 * ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 = 2 * ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 = 2 * ts + 1)]
  change (ev.getD (n + cellBase + (2 * ts - 1)) false ||
    ev.getD (n + cellBase + (2 * ts + 1)) false) = _
  rw [hkeep]
  dsimp only [UniformBoolCREWFamily.evalMem]
  cases hfind : (List.range P).find? fun p =>
      F.active n t p && F.evalMem x t (F.condCell n t p) && decide (F.writeCell n t p = a) with
  | some p =>
    have hp_mem : p < P := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp_cond := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp_cond
    have hany_t : ev.getD (n + cellBase + (ts - 1)) false = true :=
      hany_root.mpr ⟨p, hp_mem, hp_cond.1.1, hp_cond.1.2, hp_cond.2⟩
    rw [hany_t, Bool.not_true, Bool.false_and, Bool.or_false, Bool.eq_iff_iff, hval_root]
    refine ⟨?_, fun h => ⟨p, hp_mem, hp_cond.1.1, hp_cond.1.2, hp_cond.2, h⟩⟩
    rintro ⟨q, hqP, hqa, hqc, hqw, hqv⟩
    have hqp : q = p := hdisj n x t ht_lt q p hqP hp_mem hqa hqc hp_cond.1.1 hp_cond.1.2
      (hqw.trans hp_cond.2.symm)
    exact hqp ▸ hqv
  | none =>
    have hno : ∀ p < P, ¬ (F.active n t p = true ∧ F.evalMem x t (F.condCell n t p) = true ∧
        F.writeCell n t p = a) := fun p hpP h => by
      have hne := List.find?_eq_none.mp hfind p (List.mem_range.mpr hpP)
      simp only [h.1, h.2.1, h.2.2, decide_true, Bool.and_self] at hne
      exact absurd trivial hne
    have hany_f : ev.getD (n + cellBase + (ts - 1)) false = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hpP, hp⟩ := hany_root.mp h
        exact hno p hpP hp
    have hval_f : ev.getD (n + cellBase + (2 * ts - 1)) false = false :=
      Bool.eq_false_iff.mpr fun h => by
        obtain ⟨p, hpP, h1, h2, h3, _⟩ := hval_root.mp h
        exact hno p hpP ⟨h1, h2, h3⟩
    rw [hany_f, hval_f, Bool.not_false, Bool.true_and, Bool.false_or]

private theorem eval_svCircuit_eq {k : ℕ} (F : UniformBoolCREWFamily k) (hdisj : F.DisjointWrites)
    {n : ℕ} (x : BitString n) :
    (svCircuit F n).eval interpretation x 0 =
      F.evalMem x (F.numStages n) (F.outCell n) := by
  set M := F.memCells n
  set P := F.numProcs n
  set T := F.numStages n
  have hwf : Program.IsCodeFrom signature (List.ofFn x).length 0 (svGates F n) := by
    simpa only [List.length_ofFn] using isCodeFrom_svGates F n
  let ev := evalCode interpretation false (List.ofFn x) (svGates F n)
  have hmem : ∀ t ≤ T, ∀ a < M, ev.getD (svMemWire n M P t a) false = F.evalMem x t a := by
    intro t
    induction t with
    | zero =>
      intro _ a ha
      have hidx : a < svNumGates M P T := ha.trans_le (Nat.le_add_right _ _)
      have hg := getD_evalCode interpretation false (List.ofFn x) hwf (svGates_getElem? F hidx)
      rw [List.length_ofFn, svGateCode_stage0 F ha] at hg
      dsimp only [ev, svMemWire, svMemGateIdx, UniformBoolCREWFamily.evalMem]
      rw [ite_eq_left rfl, hg]
      by_cases han : a < n
      · rw [ite_eq_left han, dite_eq_left han]
        change (ev.getD a false || ev.getD a false) = x ⟨a, han⟩
        have hin : ev.getD a false = x ⟨a, han⟩ := by
          have hpre := getD_evalCode_of_lt interpretation false (List.ofFn x) (svGates F n)
            (show a < (List.ofFn x).length by
              rw [List.length_ofFn]
              exact han)
          rw [hpre, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left han]
          rfl
        rw [hin, Bool.or_self]
      · rw [ite_eq_right han, dite_eq_right han]
        rfl
    | succ t ih =>
      intro ht1 a ha
      exact eval_svGates_stage_step F hdisj x (by omega) (ih (by omega)) ha
  rw [Circuit.eval_eq_getD _ interpretation false x 0]
  have hout : ((svCircuit F n).outputs 0).toNat = svMemWire n M P T (F.outCell n) := by
    have hc := congrArg Prod.snd (code_svCircuit F n)
    simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
      and_true] at hc
    exact hc
  have hcode1 : (svCircuit F n).code.fst = svGates F n := congrArg Prod.fst (code_svCircuit F n)
  rw [hout, hcode1]
  exact hmem T le_rfl (F.outCell n) (F.outCell_lt n)

private theorem depth_not_apply (v : Fin 1 → ℕ) :
    depthInterpretation (σ := signature) 1 Op.not v = v 0 + 1 := by
  simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
  rfl

private theorem depth_bin_apply (op : Op) (hop : op = Op.and ∨ op = Op.or)
    (v : Fin (signature.Arity op) → ℕ) :
    depthInterpretation (σ := signature) 1 op v =
      max (v ⟨0, by rcases hop with rfl | rfl <;> decide⟩)
        (v ⟨1, by rcases hop with rfl | rfl <;> decide⟩) + 1 := by
  rcases hop with rfl | rfl <;>
    simp only [depthInterpretation, Pi.one_apply, Fin.foldl_succ_last, Fin.foldl_zero, Nat.zero_max]
  · rfl
  · rfl

private theorem depth_svGates_fire_and_val {k n t D : ℕ} (F : UniformBoolCREWFamily k)
    (ht_lt : t < F.numStages n)
    (hprev : ∀ a < F.memCells n,
      (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
        (svMemWire n (F.memCells n) (F.numProcs n) t a) 0 ≤ D) :
    let dp := evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)
    let M := F.memCells n
    let P := F.numProcs n
    (∀ p < P, dp.getD (svFireWire n M P t p) 0 ≤ D + 1) ∧
    (∀ p < P, dp.getD (svValWire n M P t p) 0 ≤ D + 1) := by
  intro dp M P
  have hwf : Program.IsCodeFrom signature (List.replicate n (0 : ℕ)).length 0 (svGates F n) := by
    simpa only [List.length_replicate] using isCodeFrom_svGates F n
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · have hidx : M + t * svStageSize M P + p < svNumGates M P (F.numStages n) :=
      svStage_idx_lt ht_lt (by unfold svStageSize; omega)
    have hg := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      hwf (svGates_getElem? F hidx)
    rw [List.length_replicate, svGateCode_fire F hp] at hg
    dsimp only [dp, svFireWire]
    rw [hg]
    cases F.active n t p
    · change 1 ≤ D + 1
      omega
    · rw [ite_eq_left rfl, depth_bin_apply .or (Or.inr rfl)]
      have hc : dp.getD (svMemWire n M P t (F.condCell n t p)) 0 ≤ D :=
        hprev _ (F.cells_lt n t p ht_lt hp).1
      change max (dp.getD (svMemWire n M P t (F.condCell n t p)) 0)
        (dp.getD (svMemWire n M P t (F.condCell n t p)) 0) + 1 ≤ D + 1
      omega
  · have hoff : P + p < svStageSize M P := by
      unfold svStageSize
      omega
    have hidx : M + t * svStageSize M P + P + p < svNumGates M P (F.numStages n) := by
      have h := svStage_idx_lt (M := M) (P := P) ht_lt hoff
      omega
    have hg := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      hwf (svGates_getElem? F hidx)
    rw [List.length_replicate, svGateCode_val F hp] at hg
    dsimp only [dp, svValWire]
    rw [hg]
    have ha1 : dp.getD (svMemWire n M P t (F.arg1 n t p)) 0 ≤ D :=
      hprev _ (F.cells_lt n t p ht_lt hp).2.2.1
    have ha2 : dp.getD (svMemWire n M P t (F.arg2 n t p)) 0 ≤ D :=
      hprev _ (F.cells_lt n t p ht_lt hp).2.2.2
    have hbin (op : Op) (hop : op = .and ∨ op = .or) :
        depthInterpretation (σ := signature) 1 op
          (fun m => [svMemWire n M P t (F.arg1 n t p),
            svMemWire n M P t (F.arg2 n t p)][m.val]?.elim 0 (fun w => dp.getD w 0)) ≤ D + 1 := by
      rw [depth_bin_apply op hop]
      change max (dp.getD (svMemWire n M P t (F.arg1 n t p)) 0)
        (dp.getD (svMemWire n M P t (F.arg2 n t p)) 0) + 1 ≤ D + 1
      omega
    cases F.valOp n t p <;> simp only [crewOpGate]
    · change 1 ≤ D + 1
      omega
    · rw [depth_not_apply]
      change dp.getD (svMemWire n M P t (F.arg1 n t p)) 0 + 1 ≤ D + 1
      omega
    · exact hbin .and (Or.inl rfl)
    · exact hbin .or (Or.inr rfl)

private theorem depth_svGates_cellTree_le {k n t a D base : ℕ} (F : UniformBoolCREWFamily k)
    (op : Op) (hop : op = .and ∨ op = .or) (w₁ w₂ : ℕ → ℕ)
    (hw₁ : ∀ j < F.numProcs n,
      (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
        (w₁ j) 0 ≤ D + 1)
    (hw₂ : ∀ j < F.numProcs n,
      (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
        (w₂ j) 0 ≤ D + 1)
    (hgate : ∀ j < treeSize (F.numProcs n),
      let dp :=
        evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)
      let g : Op × List ℕ :=
        if j < leafCount (F.numProcs n) then
          if j < F.numProcs n then
            if F.writeCell n t j = a then (op, [w₁ j, w₂ j]) else (.const false, [])
          else (.const false, [])
        else (.or, [base + 2 * (j - leafCount (F.numProcs n)),
          base + 2 * (j - leafCount (F.numProcs n)) + 1])
      dp.getD (base + j) 0 =
        depthInterpretation (σ := signature) 1 g.fst
          (fun m => g.snd[m.val]?.elim 0 fun x => dp.getD x 0)) :
    (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
      (base + (treeSize (F.numProcs n) - 1)) 0 ≤ D + 2 + roundCount (F.numProcs n) := by
  let dp := evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)
  set P := F.numProcs n
  set L := leafCount P
  set ts := treeSize P
  have hL2 : 2 ≤ L := two_le_leafCount (F.numProcs_pos n)
  have htree := svHeapOrTree_depth_le (dp := dp) (P := P) (base := base) (D := D + 2)
    (fun j hjL => by
      have hj_ts : j < ts := by
        dsimp only [ts, treeSize]
        omega
      rw [hgate j hj_ts, ite_eq_left hjL]
      by_cases hjP : j < P
      · rw [ite_eq_left hjP]
        by_cases hwc : F.writeCell n t j = a
        · rw [ite_eq_left hwc, depth_bin_apply op hop]
          have h1 : dp.getD (w₁ j) 0 ≤ D + 1 := hw₁ j hjP
          have h2 : dp.getD (w₂ j) 0 ≤ D + 1 := hw₂ j hjP
          change max (dp.getD (w₁ j) 0) (dp.getD (w₂ j) 0) + 1 ≤ D + 2
          omega
        · rw [ite_eq_right hwc]
          change 1 ≤ D + 2
          omega
      · rw [ite_eq_right hjP]
        change 1 ≤ D + 2
        omega)
    (fun j hjL hj_ts => by
      rw [hgate j hj_ts, ite_eq_right (Nat.not_lt.mpr hjL), depth_bin_apply .or (Or.inr rfl)]
      change max (dp.getD (base + 2 * (j - L)) 0)
        (dp.getD (base + 2 * (j - L) + 1) 0) + 1 = _
      rw [Nat.add_assoc base])
  refine htree (roundCount P) le_rfl (ts - 1) ?_
  simp only [Nat.sub_self, pow_zero, ts, treeSize]
  omega

private theorem depth_svGates_stage_step {k n t D : ℕ} (F : UniformBoolCREWFamily k)
    (ht_lt : t < F.numStages n)
    (hprev : ∀ a < F.memCells n,
      (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
        (svMemWire n (F.memCells n) (F.numProcs n) t a) 0 ≤ D)
    {a : ℕ} (ha : a < F.memCells n) :
    (evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)).getD
      (svMemWire n (F.memCells n) (F.numProcs n) (t + 1) a) 0 ≤
        D + 5 + roundCount (F.numProcs n) := by
  let dp := evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)
  set M := F.memCells n
  set P := F.numProcs n
  set ts := treeSize P
  set cb := svCellBlock P
  set cellBase := M + t * svStageSize M P + 2 * P + a * cb
  have hts : 1 ≤ ts := treeSize_pos_sv (F.numProcs_pos n)
  have hwf : Program.IsCodeFrom signature (List.replicate n (0 : ℕ)).length 0 (svGates F n) := by
    simpa only [List.length_replicate] using isCodeFrom_svGates F n
  obtain ⟨hfire_dp, hval_dp⟩ := depth_svGates_fire_and_val F ht_lt hprev
  have hcell_dp (j : ℕ) (hj : j < cb) :
      dp.getD (n + cellBase + j) 0 =
        depthInterpretation (σ := signature) 1 (svGateCode F n (cellBase + j)).fst
          (fun m => (svGateCode F n (cellBase + j)).snd[m.val]?.elim 0 fun x => dp.getD x 0) := by
    have hg := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
      hwf (svGates_getElem? F (svCell_idx_lt ht_lt ha hj))
    rw [List.length_replicate, show n + (cellBase + j) = n + cellBase + j from
      (Nat.add_assoc ..).symm] at hg
    exact hg
  have hany_dp : dp.getD (n + cellBase + (ts - 1)) 0 ≤ D + 2 + roundCount P :=
    depth_svGates_cellTree_le F (t := t) (a := a) (D := D) (base := n + cellBase)
      .or (Or.inr rfl) (svFireWire n M P t) (svFireWire n M P t) hfire_dp hfire_dp fun j hj_ts => by
        dsimp only
        have hj_ts' : j < ts := hj_ts
        have hj_cb : j < cb := by
          dsimp only [cb, svCellBlock]
          omega
        change dp.getD (n + cellBase + j) 0 = _
        rw [hcell_dp j hj_cb, svGateCode_cell F ha hj_cb, ite_eq_left hj_ts']
  have hval_root_dp : dp.getD (n + cellBase + (2 * ts - 1)) 0 ≤ D + 2 + roundCount P := by
    have h := depth_svGates_cellTree_le F (t := t) (a := a) (D := D) (base := n + cellBase + ts)
      .and (Or.inl rfl) (svFireWire n M P t) (svValWire n M P t) hfire_dp hval_dp fun j' hj_ts => by
        dsimp only
        have hj_ts' : j' < ts := hj_ts
        have hj_cb : ts + j' < cb := by
          dsimp only [cb, svCellBlock]
          omega
        change dp.getD (n + cellBase + ts + j') 0 = _
        rw [Nat.add_assoc (n + cellBase), hcell_dp (ts + j') hj_cb, svGateCode_cell F ha hj_cb,
          ite_eq_right (by omega : ¬ ts + j' < ts), ite_eq_left (by omega : ts + j' < 2 * ts),
          Nat.add_sub_cancel_left ts j']
    rwa [show n + cellBase + ts + (ts - 1) = n + cellBase + (2 * ts - 1) by omega] at h
  have hnot_dp : dp.getD (n + cellBase + 2 * ts) 0 ≤ D + 3 + roundCount P := by
    have hj : 2 * ts < cb := by
      dsimp only [cb, svCellBlock]
      omega
    rw [hcell_dp _ hj, svGateCode_cell F ha hj, ite_eq_right (by omega : ¬ 2 * ts < ts),
      ite_eq_right (by omega : ¬ 2 * ts < 2 * ts), ite_eq_left rfl, depth_not_apply]
    change dp.getD (n + cellBase + (ts - 1)) 0 + 1 ≤ D + 3 + roundCount P
    omega
  have hkeep_dp : dp.getD (n + cellBase + (2 * ts + 1)) 0 ≤ D + 4 + roundCount P := by
    have hj : 2 * ts + 1 < cb := by
      dsimp only [cb, svCellBlock]
      omega
    rw [hcell_dp _ hj, svGateCode_cell F ha hj, ite_eq_right (by omega : ¬ 2 * ts + 1 < ts),
      ite_eq_right (by omega : ¬ 2 * ts + 1 < 2 * ts),
      ite_eq_right (by omega : ¬ 2 * ts + 1 = 2 * ts), ite_eq_left rfl,
      depth_bin_apply .and (Or.inl rfl)]
    have hold : dp.getD (svMemWire n M P t a) 0 ≤ D := hprev a ha
    change max (dp.getD (n + cellBase + 2 * ts) 0) (dp.getD (svMemWire n M P t a) 0) + 1 ≤ _
    omega
  have hj2 : 2 * ts + 2 < cb := by
    dsimp only [cb, svCellBlock]
    omega
  have hwire : svMemWire n M P (t + 1) a = n + cellBase + (2 * ts + 2) := by
    dsimp only [svMemWire, svMemGateIdx, cellBase, cb, ts]
    rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel]
    omega
  change dp.getD (svMemWire n M P (t + 1) a) 0 ≤ _
  rw [hwire, hcell_dp _ hj2, svGateCode_cell F ha hj2,
    ite_eq_right (by omega : ¬ 2 * ts + 2 < ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 < 2 * ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 = 2 * ts),
    ite_eq_right (by omega : ¬ 2 * ts + 2 = 2 * ts + 1), depth_bin_apply .or (Or.inr rfl)]
  change max (dp.getD (n + cellBase + (2 * ts - 1)) 0)
    (dp.getD (n + cellBase + (2 * ts + 1)) 0) + 1 ≤ _
  omega

private theorem depth_svCircuit_le {k : ℕ} (F : UniformBoolCREWFamily k) :
    ∃ C : ℕ, ∀ n : ℕ, (svCircuit F n).depth ≤ C * (Nat.log 2 n + 1) ^ (k + 1) := by
  obtain ⟨A, d, hP_poly⟩ := polynomiallyBounded_iff_le.mp F.poly_numProcs
  set Bp := Nat.size (A + 1) + d + 2
  set C := (F.stageConst + 1) * (Bp + 5) + 1
  refine ⟨C, fun n => ?_⟩
  set M := F.memCells n
  set P := F.numProcs n
  set T := F.numStages n
  set r := roundCount P
  have hwf : Program.IsCodeFrom signature (List.replicate n (0 : ℕ)).length 0 (svGates F n) := by
    simpa only [List.length_replicate] using isCodeFrom_svGates F n
  let dp := evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0) (svGates F n)
  have hdp_in : ∀ a < n, dp.getD a 0 = 0 := fun a ha => by
    have hpre := getD_evalCode_of_lt (depthInterpretation (σ := signature) 1) 0
      (List.replicate n 0) (svGates F n) (by rw [List.length_replicate]; exact ha)
    rw [hpre, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [ha]
  have hmem_dp : ∀ t ≤ T, ∀ a < M, dp.getD (svMemWire n M P t a) 0 ≤ 1 + t * (r + 5) := by
    intro t
    induction t with
    | zero =>
      intro _ a ha
      have hidx : a < svNumGates M P T := ha.trans_le (Nat.le_add_right _ _)
      have hg := getD_evalCode (depthInterpretation (σ := signature) 1) 0 (List.replicate n 0)
        hwf (svGates_getElem? F hidx)
      rw [List.length_replicate, svGateCode_stage0 F ha] at hg
      dsimp only [dp, svMemWire, svMemGateIdx]
      rw [ite_eq_left rfl, hg]
      by_cases han : a < n
      · rw [ite_eq_left han, depth_bin_apply .or (Or.inr rfl)]
        change max (dp.getD a 0) (dp.getD a 0) + 1 ≤ _
        rw [hdp_in a han]
        omega
      · rw [ite_eq_right han]
        change 1 ≤ 1 + 0 * (r + 5)
        omega
    | succ t ih =>
      intro ht1 a ha
      have hstep : dp.getD (svMemWire n M P (t + 1) a) 0 ≤ 1 + t * (r + 5) + 5 + r :=
        depth_svGates_stage_step F (by omega) (ih (by omega)) ha
      have harith : 1 + t * (r + 5) + 5 + r = 1 + (t + 1) * (r + 5) := by ring
      omega
  have hdepth_eq : (svCircuit F n).depth = dp.getD (svMemWire n M P T (F.outCell n)) 0 := by
    rw [← depthCode_code, code_svCircuit]
    simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
    rfl
  rw [hdepth_eq]
  have hbound := hmem_dp T le_rfl (F.outCell n) (F.outCell_lt n)
  set logN := Nat.log 2 n + 1
  have hlog_pos : 1 ≤ logN := Nat.succ_pos _
  have hr_le : r ≤ Bp * logN := by
    have hn1 : n + 1 ≤ 2 ^ logN := Nat.lt_pow_succ_log_self one_lt_two n
    have hpow : (n + 1) ^ d ≤ 2 ^ (d * logN) := by
      calc (n + 1) ^ d ≤ (2 ^ logN) ^ d := Nat.pow_le_pow_left hn1 d
        _ = 2 ^ (logN * d) := (pow_mul 2 logN d).symm
        _ = 2 ^ (d * logN) := by rw [Nat.mul_comm]
    have hP_lt : P < 2 ^ (Nat.size (A + 1) + d * logN) := by
      calc P ≤ A * (n + 1) ^ d := hP_poly n
        _ < (A + 1) * (n + 1) ^ d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self A)
            (Nat.pow_pos (Nat.succ_pos n))
        _ < 2 ^ Nat.size (A + 1) * 2 ^ (d * logN) :=
            Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) hpow (Nat.two_pow_pos _)
        _ = 2 ^ (Nat.size (A + 1) + d * logN) := (pow_add ..).symm
    have hsz : r ≤ Nat.size (A + 1) + d * logN := Nat.size_le.mpr hP_lt
    dsimp only [Bp]
    nlinarith
  have hT_le : T ≤ F.stageConst * logN ^ k := F.numStages_le n
  have h1_le : 1 ≤ logN ^ (k + 1) := Nat.one_le_pow (k + 1) logN hlog_pos
  have hmul : T * (r + 5) ≤ (F.stageConst * logN ^ k) * ((Bp + 5) * logN) :=
    Nat.mul_le_mul hT_le (by nlinarith)
  have heq_pow : (F.stageConst * logN ^ k) * ((Bp + 5) * logN) =
      (F.stageConst * (Bp + 5)) * logN ^ (k + 1) := by
    rw [pow_succ]
    ring
  rw [heq_pow] at hmul
  have hC : F.stageConst * (Bp + 5) + 1 ≤ C := by
    dsimp only [C]
    nlinarith
  nlinarith

private theorem singletonNatList_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ComputableInSpace (fun x => [f x]) encIn (encList encNat) Bs :=
  (budget_comp_linear (ComputableInSpace.delimit encNat) hf).of_enc_eq fun _ => by
    simp only [encList_cons, encList_nil, List.append_nil, encBits_apply]

private theorem crewOpGate_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {op : α → Op} {w₁ w₂ : α → ℕ}
    (hop : ComputableInSpace op encIn encOp Bs)
    (hw₁ : ComputableInSpace w₁ encIn encNat Bs)
    (hw₂ : ComputableInSpace w₂ encIn encNat Bs) :
    ComputableInSpace (fun x => crewOpGate (op x) (w₁ x) (w₂ x)) encIn encGate Bs := by
  have hconst_f : ComputableInSpace (fun _ : α => (Op.const false, ([] : List ℕ)))
      encIn encGate Bs := budget_const _
  have hconst_t : ComputableInSpace (fun _ : α => (Op.const true, ([] : List ℕ)))
      encIn encGate Bs := budget_const _
  have hnot := budget_prod (budget_const (encB := encOp) Op.not) (singletonNatList_inSpace hw₁)
  have hand := binaryGate_inSpace .and hw₁ hw₂
  have hor := binaryGate_inSpace .or hw₁ hw₂
  have his_cf : ComputableInSpace (fun x => decide (op x = .const false)) encIn encBool Bs :=
    budget_finite (encC := encBool) (fun o : Op => decide (o = .const false)) hop
  have his_ct : ComputableInSpace (fun x => decide (op x = .const true)) encIn encBool Bs :=
    budget_finite (encC := encBool) (fun o : Op => decide (o = .const true)) hop
  have his_not : ComputableInSpace (fun x => decide (op x = .not)) encIn encBool Bs :=
    budget_finite (encC := encBool) (fun o : Op => decide (o = .not)) hop
  have his_and : ComputableInSpace (fun x => decide (op x = .and)) encIn encBool Bs :=
    budget_finite (encC := encBool) (fun o : Op => decide (o = .and)) hop
  refine (budget_ite his_cf hconst_f
    (budget_ite his_ct hconst_t
      (budget_ite his_not hnot
        (budget_ite his_and hand hor)))).of_enc_eq fun x => ?_
  cases op x with
  | const c => cases c <;> simp [crewOpGate]
  | not => simp [crewOpGate]
  | and => simp [crewOpGate]
  | or => simp [crewOpGate]

private theorem svStepIn_projs :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.fst.snd.fst)
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => p.fst.snd.snd)
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) := by
  have hin : (fun p => (WriterSpec.encStepIn p).length) ≼ fun p => wBudget p.fst :=
    .of_le_linear 2 0 fun p => by
      rw [length_encProd, encBool_apply, List.length_singleton]
      dsimp only [wBudget]
      omega
  have hs := (ComputableInSpace.fst encNat3 encBool).weaken hin
  exact ⟨ComputableInSpace.fst' (ComputableInSpace.snd' hs),
    ComputableInSpace.snd' (ComputableInSpace.snd' hs)⟩

private theorem svGeom_inSpace {k : ℕ} (F : UniformBoolCREWFamily k) :
    ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => F.memCells p.fst.snd.fst)
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => F.numProcs p.fst.snd.fst)
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => leafCount (F.numProcs p.fst.snd.fst))
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => treeSize (F.numProcs p.fst.snd.fst))
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => svCellBlock (F.numProcs p.fst.snd.fst))
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) ∧
      ComputableInSpace
        (fun p : (ℕ × ℕ × ℕ) × Bool => svStageSize (F.memCells p.fst.snd.fst)
          (F.numProcs p.fst.snd.fst))
        WriterSpec.encStepIn encNat (fun p => wBudget p.fst) := by
  have hn := svStepIn_projs.1
  have hM := budget_comp_linear F.inSpace_memCells hn
  have hP := budget_comp_linear F.inSpace_numProcs hn
  have hL := leafCount_inSpace hP
  have hts : ComputableInSpace (fun p : (ℕ × ℕ × ℕ) × Bool => treeSize (F.numProcs p.fst.snd.fst))
      WriterSpec.encStepIn encNat (fun p => wBudget p.fst) :=
    budget_natSub (budget_natMul (budget_const 2) hL) (budget_const 1)
  have hcb : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => svCellBlock (F.numProcs p.fst.snd.fst))
      WriterSpec.encStepIn encNat (fun p => wBudget p.fst) :=
    budget_natAdd (budget_natMul (budget_const 2) hts) (budget_const 3)
  have hss : ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => svStageSize (F.memCells p.fst.snd.fst)
        (F.numProcs p.fst.snd.fst))
      WriterSpec.encStepIn encNat (fun p => wBudget p.fst) :=
    budget_natAdd (budget_natMul (budget_const 2) hP) (budget_natMul hM hcb)
  exact ⟨hM, hP, hL, hts, hcb, hss⟩

private theorem svMemWire_inSpace {k : ℕ} (F : UniformBoolCREWFamily k)
    {t a : (ℕ × ℕ × ℕ) × Bool → ℕ}
    (ht : ComputableInSpace t WriterSpec.encStepIn encNat fun p => wBudget p.fst)
    (ha : ComputableInSpace a WriterSpec.encStepIn encNat fun p => wBudget p.fst) :
    ComputableInSpace (fun x => svMemWire x.fst.snd.fst (F.memCells x.fst.snd.fst)
        (F.numProcs x.fst.snd.fst) (t x) (a x))
      WriterSpec.encStepIn encNat fun p => wBudget p.fst := by
  have hn := svStepIn_projs.1
  obtain ⟨hM, hP, _, hts, hcb, hss⟩ := svGeom_inSpace F
  have h2P := budget_natMul (budget_const 2) hP
  have hgt := budget_natAdd
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd hM (budget_natMul (budget_natSub ht (budget_const 1)) hss)) h2P)
      (budget_natMul ha hcb))
    (budget_natAdd (budget_natMul (budget_const 2) hts) (budget_const 2))
  have hidx : ComputableInSpace (fun x => svMemGateIdx (F.memCells x.fst.snd.fst)
      (F.numProcs x.fst.snd.fst) (t x) (a x))
      WriterSpec.encStepIn encNat fun p => wBudget p.fst := by
    simpa only [svMemGateIdx, decide_eq_true_eq] using
      budget_ite (budget_natEq ht (budget_const 0)) ha hgt
  exact budget_natAdd hn hidx

private def svCellGate {k : ℕ} (F : UniformBoolCREWFamily k) (n t a j : ℕ) : Op × List ℕ :=
  let M := F.memCells n
  let P := F.numProcs n
  let L := leafCount P
  let ts := treeSize P
  let cb := svCellBlock P
  let cellBase := M + t * svStageSize M P + 2 * P + a * cb
  if j < ts then
    if j < L then
      if j < P then
        if F.writeCell n t j = a then (.or, [svFireWire n M P t j, svFireWire n M P t j])
        else (.const false, [])
      else (.const false, [])
    else (.or, [n + cellBase + 2 * (j - L), n + cellBase + 2 * (j - L) + 1])
  else if j < 2 * ts then
    let j' := j - ts
    if j' < L then
      if j' < P then
        if F.writeCell n t j' = a then (.and, [svFireWire n M P t j', svValWire n M P t j'])
        else (.const false, [])
      else (.const false, [])
    else (.or, [n + cellBase + ts + 2 * (j' - L), n + cellBase + ts + 2 * (j' - L) + 1])
  else if j = 2 * ts then (.not, [n + cellBase + (ts - 1)])
  else if j = 2 * ts + 1 then (.and, [n + cellBase + 2 * ts, svMemWire n M P t a])
  else (.or, [n + cellBase + (2 * ts - 1), n + cellBase + (2 * ts + 1)])

private theorem svCellGate_inSpace {k : ℕ} (F : UniformBoolCREWFamily k)
    {t a j : (ℕ × ℕ × ℕ) × Bool → ℕ}
    (ht : ComputableInSpace t WriterSpec.encStepIn encNat fun p => wBudget p.fst)
    (ha : ComputableInSpace a WriterSpec.encStepIn encNat fun p => wBudget p.fst)
    (hj : ComputableInSpace j WriterSpec.encStepIn encNat fun p => wBudget p.fst) :
    ComputableInSpace (fun x => svCellGate F x.fst.snd.fst (t x) (a x) (j x))
      WriterSpec.encStepIn encGate fun p => wBudget p.fst := by
  have hn := svStepIn_projs.1
  obtain ⟨hM, hP, hL, hts, hcb, hss⟩ := svGeom_inSpace F
  have h2ts := budget_natMul (budget_const 2) hts
  have h2P := budget_natMul (budget_const 2) hP
  have hstageBase := budget_natAdd hM (budget_natMul ht hss)
  have hcellBase := budget_natAdd (budget_natAdd hstageBase h2P) (budget_natMul ha hcb)
  have htri {p : (ℕ × ℕ × ℕ) × Bool → ℕ}
      (hp : ComputableInSpace p WriterSpec.encStepIn encNat fun q => wBudget q.fst) :=
    encCREWIndex_mk_budget hn ht hp
  have hfireW {p : (ℕ × ℕ × ℕ) × Bool → ℕ}
      (hp : ComputableInSpace p WriterSpec.encStepIn encNat fun q => wBudget q.fst) :=
    budget_natAdd hn (budget_natAdd hstageBase hp)
  have hvalW {p : (ℕ × ℕ × ℕ) × Bool → ℕ}
      (hp : ComputableInSpace p WriterSpec.encStepIn encNat fun q => wBudget q.fst) :=
    budget_natAdd hn (budget_natAdd (budget_natAdd hstageBase hP) hp)
  have hfalse : ComputableInSpace (fun _ : (ℕ × ℕ × ℕ) × Bool => (Op.const false, ([] : List ℕ)))
      WriterSpec.encStepIn encGate fun p => wBudget p.fst := budget_const _
  have hwc_j := budget_comp_linear F.inSpace_writeCell (htri hj)
  have hfw_j := hfireW hj
  have hbase1 := budget_natAdd (budget_natAdd hn hcellBase)
    (budget_natMul (budget_const 2) (budget_natSub hj hL))
  have htree1 := budget_ite (budget_natLt hj hL)
    (budget_ite (budget_natLt hj hP)
      (budget_ite (budget_natEq hwc_j ha) (binaryGate_inSpace .or hfw_j hfw_j) hfalse) hfalse)
    (binaryGate_inSpace .or hbase1 (budget_natAdd hbase1 (budget_const 1)))
  have hj' := budget_natSub hj hts
  have hwc_j' := budget_comp_linear F.inSpace_writeCell (htri hj')
  have hbase2 := budget_natAdd (budget_natAdd (budget_natAdd hn hcellBase) hts)
    (budget_natMul (budget_const 2) (budget_natSub hj' hL))
  have htree2 := budget_ite (budget_natLt hj' hL)
    (budget_ite (budget_natLt hj' hP)
      (budget_ite (budget_natEq hwc_j' ha)
        (binaryGate_inSpace .and (hfireW hj') (hvalW hj')) hfalse) hfalse)
    (binaryGate_inSpace .or hbase2 (budget_natAdd hbase2 (budget_const 1)))
  have hnot_gate := budget_prod (budget_const (encB := encOp) Op.not)
    (singletonNatList_inSpace
      (budget_natAdd (budget_natAdd hn hcellBase) (budget_natSub hts (budget_const 1))))
  have hkeep_gate := binaryGate_inSpace .and
    (budget_natAdd (budget_natAdd hn hcellBase) h2ts) (svMemWire_inSpace F ht ha)
  have hnew_gate := binaryGate_inSpace .or
    (budget_natAdd (budget_natAdd hn hcellBase) (budget_natSub h2ts (budget_const 1)))
    (budget_natAdd (budget_natAdd hn hcellBase) (budget_natAdd h2ts (budget_const 1)))
  refine (budget_ite (budget_natLt hj hts) htree1
    (budget_ite (budget_natLt hj h2ts) htree2
      (budget_ite (budget_natEq hj h2ts) hnot_gate
        (budget_ite (budget_natEq hj (budget_natAdd h2ts (budget_const 1)))
          hkeep_gate hnew_gate)))).of_enc_eq fun x => ?_
  congr 1
  simp only [decide_eq_true_eq]
  rfl

private theorem svGateCode_inSpace {k : ℕ} (F : UniformBoolCREWFamily k) :
    ComputableInSpace
      (fun p : (ℕ × ℕ × ℕ) × Bool => svGateCode F p.fst.snd.fst p.fst.snd.snd)
      WriterSpec.encStepIn encGate fun p => wBudget p.fst := by
  obtain ⟨hn, hi⟩ := svStepIn_projs
  obtain ⟨hM, hP, _, _, hcb, hss⟩ := svGeom_inSpace F
  have h2P := budget_natMul (budget_const 2) hP
  have hi' := budget_natSub hi hM
  have ht := budget_natDiv hi' hss
  have hr := budget_natMod hi' hss
  have htri {p : (ℕ × ℕ × ℕ) × Bool → ℕ}
      (hp : ComputableInSpace p WriterSpec.encStepIn encNat fun q => wBudget q.fst) :=
    encCREWIndex_mk_budget hn ht hp
  have hstage0 := budget_ite (budget_natLt hi hn)
    (binaryGate_inSpace .or hi hi) (budget_const (encB := encGate) (.const false, []))
  have hact_r := budget_comp_linear F.inSpace_active (htri hr)
  have hcw_r := svMemWire_inSpace F ht (budget_comp_linear F.inSpace_condCell (htri hr))
  have hbr_fire := budget_ite hact_r (binaryGate_inSpace .or hcw_r hcw_r)
    (budget_const (encB := encGate) (.const false, []))
  have hp_val := budget_natSub hr hP
  have hbr_val := crewOpGate_inSpace
    (budget_comp_linear F.inSpace_valOp (htri hp_val))
    (svMemWire_inSpace F ht (budget_comp_linear F.inSpace_arg1 (htri hp_val)))
    (svMemWire_inSpace F ht (budget_comp_linear F.inSpace_arg2 (htri hp_val)))
  have hu := budget_natSub hr h2P
  have hcell_br := svCellGate_inSpace F ht (budget_natDiv hu hcb) (budget_natMod hu hcb)
  have hbody := budget_ite (budget_natLt hr hP) hbr_fire
    (budget_ite (budget_natLt hr h2P) hbr_val hcell_br)
  refine (budget_ite (budget_natLt hi hM) hstage0 hbody).of_enc_eq fun x => ?_
  congr 1
  simp only [decide_eq_true_eq]
  rfl

private theorem computableInLogSpace_svCircuit {k : ℕ} (F : UniformBoolCREWFamily k) :
    ComputableInLogSpace (fun n => (⟨n, svCircuit F n⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hn := svStepIn_projs.1
  obtain ⟨hM, _, _, _, _, hss⟩ := svGeom_inSpace F
  have hT := budget_comp_linear F.inSpace_numStages hn
  have hout := budget_comp_linear F.inSpace_outCell hn
  have hnumG := budget_natAdd hM (budget_natMul hT hss)
  have hpoly_T : PolynomiallyBounded F.numStages := by
    have hdom : PolynomiallyBounded fun n => F.stageConst * (n + 1) ^ k := by fun_prop
    refine hdom.mono_of_le fun n => (F.numStages_le n).trans ?_
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.log_le_self 2 n) 1) k)
  have hpoly_numG : PolynomiallyBounded
      fun n => svNumGates (F.memCells n) (F.numProcs n) (F.numStages n) := by
    have hM_p := F.poly_memCells
    have hP_p := F.poly_numProcs
    have hdom : PolynomiallyBounded fun n =>
        F.memCells n + F.numStages n *
          (2 * F.numProcs n + F.memCells n * (8 * F.numProcs n + 3)) :=
      by fun_prop
    refine hdom.mono_of_le fun n => ?_
    have hL_le : leafCount (F.numProcs n) ≤ 2 * F.numProcs n :=
      leafCount_le_two_mul (F.numProcs_pos n)
    have hcb_le : svCellBlock (F.numProcs n) ≤ 8 * F.numProcs n + 3 := by
      dsimp only [svCellBlock, treeSize]
      omega
    dsimp only [svNumGates, svStageSize]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcb_le) _)) _
  exact computableInLogSpace_encCircuit (svCircuit F)
    (fun n => svNumGates (F.memCells n) (F.numProcs n) (F.numStages n))
    (svGateCode F)
    (fun n => svMemWire n (F.memCells n) (F.numProcs n) (F.numStages n) (F.outCell n))
    (fun n => code_svCircuit F n)
    hpoly_numG
    (by simpa only [svNumGates] using hnumG)
    (svGateCode_inSpace F)
    (svMemWire_inSpace F hT hout)

end StockmeyerVishkin

/-- **Static-addressing 1-bit Boolean `CREW`-to-`LogspaceUniformNC (k + 1)` compilation** (the
write-resolution OR-tree depth-expansion step, after [StockmeyerVishkin1984] and [Vollmer1999],
Chapter 4): every `L`-uniform polynomial-processor static-addressing 1-bit Boolean `CREW` schedule
family (fixed addresses `condCell`, `writeCell`, `arg1`, `arg2` per `(n, t, p)`) running in
`O((log₂ n)^k)` write-conflict-free stages decides a language in `LogspaceUniformNC (k + 1)`. Full
word-width indirect-addressing PRAM simulation is outside the scope of this theorem. -/
theorem mem_LUniformNC_succ_of_uniformBoolCREWFamily {k : ℕ} (F : UniformBoolCREWFamily k)
    (hdisj : F.DisjointWrites) :
    F.language ∈ LogspaceUniformNC (k + 1) := by
  obtain ⟨C, hC⟩ := depth_svCircuit_le F
  refine ⟨svCircuit F, computableInLogSpace_svCircuit F, C, fun n => ⟨fun x => ?_, hC n⟩⟩
  funext j
  fin_cases j
  change (svCircuit F n).eval interpretation x 0 = F.language.slice n x
  rw [Bool.eq_iff_iff, eval_svCircuit_eq F hdisj x, Language.slice_eq_true_iff]
  dsimp only [UniformBoolCREWFamily.language, Set.mem_ofPred_eq]
  have hcongr : ∀ {m : ℕ} (y : BitString m) (hm : m = n),
      (∀ i : Fin m, y i = x ⟨i.val, hm ▸ i.isLt⟩) →
      (F.evalMem x (F.numStages n) (F.outCell n) = true ↔
        F.evalMem y (F.numStages m) (F.outCell m) = true) := by
    intro m y hm hy
    subst hm
    have hxy : y = x := funext hy
    rw [hxy]
  exact hcongr (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i.val]) List.length_ofFn
    fun i => by simp

end Cslib.Circuits.Boolean.ParallelMSF
