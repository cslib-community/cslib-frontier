/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.SPACETM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# `PSPACE`-Completeness of Succinct Graph Connectivity and `st`-Connectivity

This module formalizes undirected succinct graph connectivity (`SuccinctConn`) and undirected
succinct graph `st`-connectivity (`SuccinctSTConn`), where an undirected simple graph on
`2 ^ numBits` vertices `{0, 1} ^ numBits` is given succinctly by a De Morgan Boolean circuit
over `Cslib.Circuits.Boolean.signature` with `2 * numBits` inputs and `1` output, and proves both
problems `PSPACEComplete` under polynomial-time many-one reductions
([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992], [Savitch1970]).

## Source → Lean mapping

* **Succinct undirected graph model**: `SuccinctGraphInstance` pairs a unary vertex bit-width
  `numBits` with a single-output De Morgan Boolean circuit `circuit : Σ m, Circuit signature m 1`;
  `WellFormed` requires `circuit.fst = 2 * numBits`. `toSimpleGraph` forms the loopless undirected
  simple graph on `BitString numBits` with edge relation
  `u ≠ v ∧ (rawAdj u v || rawAdj v u) = true` (symmetrizing the circuit output and dropping
  self-loops).
* **Decision problems**: `SuccinctSTConn` asks whether a well-formed `SuccinctSTGraphInstance`
  `(graph, src, dst)` has `toSimpleGraph.Reachable src dst`; `SuccinctConn` asks whether a
  well-formed `SuccinctGraphInstance` has `toSimpleGraph.Connected`.
* **`PSPACE` membership**: `SuccinctSTConn_mem_PSPACE` and `SuccinctConn_mem_PSPACE` decide
  reachability in polynomial space via Savitch's midpoint recursion (`Cslib.Reachability.reach`,
  `ComputableInPolySpace.reach`), using universal quantification over `BitString numBits` via
  `setOf_exists_mem_PSPACE` and `compl_mem_PSPACE` for connectivity.
* **`PSPACE`-hardness**: `SuccinctSTConn_pspaceHard` and `SuccinctConn_pspaceHard` reduce from
  `SPACETM` (`SPACETM.pspaceComplete`) by compiling clocked, padded `Universal.SpaceLoopState`
  step-graph adjacency predicates uniformly into De Morgan circuits via
  `CircuitValue.exists_uniformCircuitFamily`.

## Main definitions

* `Cslib.Complexity.SuccinctGraphInstance`, `Cslib.Complexity.encSuccinctGraph`: succinct
  undirected graph instances and their canonical binary encoding.
* `Cslib.Complexity.SuccinctSTGraphInstance`, `Cslib.Complexity.encSuccinctSTGraph`: succinct
  `st`-connectivity instances and their canonical binary encoding.
* `Cslib.Complexity.SuccinctGraphInstance.toSimpleGraph`: the undirected simple graph on
  `Fin g.numBits → Bool` encoded by a succinct graph instance.
* `Cslib.Complexity.SuccinctConn`, `Cslib.Complexity.SuccinctSTConn`: the succinct connectivity
  and `st`-connectivity decision problems.

## Main results

* `Cslib.Complexity.SuccinctSTConn_mem_PSPACE`, `Cslib.Complexity.SuccinctConn_mem_PSPACE`:
  membership in `PSPACE` via Savitch's midpoint reachability algorithm.
* `Cslib.Complexity.SuccinctSTConn_pspaceHard`, `Cslib.Complexity.SuccinctConn_pspaceHard`:
  `PSPACE`-hardness via polynomial-time many-one reductions from `SPACETM`.
* `Cslib.Complexity.SuccinctSTConn_pspaceComplete`,
  `Cslib.Complexity.SuccinctConn_pspaceComplete`: `PSPACE`-completeness of both problems.

## References

* [H. Galperin, A. Wigderson, *Succinct Representations of Graphs*][GalperinWigderson1983]
  (background on circuit-succinct graph representations)
* [C. H. Papadimitriou and M. Yannakakis, *A Note on Succinct Representations of Graphs*,
  Information and Control 71(3):181–185, 1986][PapadimitriouYannakakis1986]
* [J. L. Balcázar, A. Lozano, and J. Torán, *The Complexity of Algorithmic Problems on Succinct
  Instances*, Computer Science: Research and Applications, 351–377, 1992][BalcazarLozanoToran1992]
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Reachability
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### 1. Succinct Graph Instances and Decision Problems -/

/-- An instance of succinct undirected graph connectivity: a vertex bit-width `numBits` and a
De Morgan Boolean circuit `circuit` whose inputs encode pairs of vertex bit-strings. -/
@[ext]
structure SuccinctGraphInstance where
  /-- Number of bits per vertex label (`2 ^ numBits` vertices). -/
  numBits : ℕ
  /-- De Morgan Boolean circuit encoding the edge relation. -/
  circuit : Σ m, Circuit Boolean.signature m 1

/-- Canonical binary encoding of `SuccinctGraphInstance`: `numBits` in unary and `circuit` via
`Boolean.encCircuit 1`. -/
enc_structure encSuccinctGraph : SuccinctGraphInstance where
  numBits : encUnary,
  circuit : (Boolean.encCircuit 1)

attribute [fun_prop] encSuccinctGraph_numBits_polyTime
  encSuccinctGraph_circuit_polyTime
  encSuccinctGraph_mk_polyTime

/-- An instance of succinct undirected `st`-connectivity: a succinct graph together with source
and target vertex bit-strings. -/
@[ext]
structure SuccinctSTGraphInstance where
  /-- Underlying succinct graph. -/
  graph : SuccinctGraphInstance
  /-- Source vertex bit-string. -/
  src : List Bool
  /-- Target vertex bit-string. -/
  dst : List Bool

/-- Canonical binary encoding of `SuccinctSTGraphInstance`. -/
enc_structure encSuccinctSTGraph : SuccinctSTGraphInstance where
  graph : encSuccinctGraph,
  src : encBits,
  dst : encBits

attribute [fun_prop] encSuccinctSTGraph_graph_polyTime
  encSuccinctSTGraph_src_polyTime
  encSuccinctSTGraph_dst_polyTime
  encSuccinctSTGraph_mk_polyTime

namespace SuccinctGraphInstance

/-- Raw directed evaluation of the succinct circuit on `(u, v)`, independently truncating or
right-padding `u` and `v` with `false` to `g.numBits` bits. -/
@[expose] def rawAdj (g : SuccinctGraphInstance) (u v : List Bool) : Bool :=
  let u' := (u ++ List.replicate g.numBits false).take g.numBits
  let v' := (v ++ List.replicate g.numBits false).take g.numBits
  g.circuit.snd.eval Boolean.interpretation (BitString.ofList g.circuit.fst (u' ++ v')) 0

/-- Symmetrized undirected edge predicate of `g`. -/
@[expose] def adj (g : SuccinctGraphInstance) (u v : List Bool) : Bool :=
  g.rawAdj u v || g.rawAdj v u

/-- Well-formedness: the circuit expects exactly `2 * g.numBits` input bits. -/
@[expose] def WellFormed (g : SuccinctGraphInstance) : Prop :=
  g.circuit.fst = 2 * g.numBits

instance (g : SuccinctGraphInstance) : Decidable g.WellFormed :=
  inferInstanceAs (Decidable (g.circuit.fst = 2 * g.numBits))

/-- The undirected simple graph on `Fin g.numBits → Bool` encoded by `g`. -/
@[expose] def toSimpleGraph (g : SuccinctGraphInstance) : SimpleGraph (Fin g.numBits → Bool) where
  Adj u v := u ≠ v ∧ g.adj (List.ofFn u) (List.ofFn v) = true
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by simpa [adj, Bool.or_comm] using h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[fun_prop]
theorem computableInPolyTime_adj {α : Type} {encIn : α ↪ List Bool}
    {g : α → SuccinctGraphInstance} {u v : α → List Bool}
    (hg : ComputableInPolyTime g encIn encSuccinctGraph)
    (hu : ComputableInPolyTime u encIn encBits)
    (hv : ComputableInPolyTime v encIn encBits) :
    ComputableInPolyTime (fun a => (g a).adj (u a) (v a)) encIn encBool := by
  unfold adj rawAdj
  polytime

@[fun_prop]
theorem computableInPolyTime_wellFormed {α : Type} {encIn : α ↪ List Bool}
    {g : α → SuccinctGraphInstance}
    (hg : ComputableInPolyTime g encIn encSuccinctGraph) :
    ComputableInPolyTime (fun a => decide (g a).WellFormed) encIn encBool := by
  have hpair : ComputableInPolyTime
      (fun a => ((g a).circuit.1, (g a).circuit.2.code))
      encIn (encProd encUnary Boolean.encCode) :=
    (encSuccinctGraph_circuit_polyTime hg).of_enc_eq fun _ => rfl
  have hc1 : ComputableInPolyTime (fun a => (g a).circuit.1) encIn encUnary := hpair.fst'
  unfold WellFormed
  polytime

end SuccinctGraphInstance

namespace SuccinctSTGraphInstance

/-- Well-formedness: the graph is well-formed and both `src` and `dst` have length `numBits`. -/
@[expose] def WellFormed (a : SuccinctSTGraphInstance) : Prop :=
  a.graph.WellFormed ∧ a.src.length = a.graph.numBits ∧ a.dst.length = a.graph.numBits

instance (a : SuccinctSTGraphInstance) : Decidable a.WellFormed :=
  inferInstanceAs (Decidable
    (a.graph.WellFormed ∧ a.src.length = a.graph.numBits ∧ a.dst.length = a.graph.numBits))

end SuccinctSTGraphInstance

/-- **Undirected succinct graph `st`-connectivity (`SuccinctSTConn`)**: well-formed instances in
which `dst` is reachable from `src` in `a.graph.toSimpleGraph`. -/
@[expose] def SuccinctSTConn : Set SuccinctSTGraphInstance :=
  {a | a.WellFormed ∧
    a.graph.toSimpleGraph.Reachable
      (BitString.ofList a.graph.numBits a.src)
      (BitString.ofList a.graph.numBits a.dst)}

/-- **Undirected succinct graph connectivity (`SuccinctConn`)**: well-formed instances whose
encoded graph `g.toSimpleGraph` is connected. -/
@[expose] def SuccinctConn : Set SuccinctGraphInstance :=
  {g | g.WellFormed ∧ g.toSimpleGraph.Connected}

/-! ### 2. `PSPACE` Membership via Savitch's Algorithm -/

private theorem reachable_iff_relatesWithinSteps (g : SuccinctGraphInstance)
    (u v : Fin g.numBits → Bool) :
    g.toSimpleGraph.Reachable u v ↔
      Relation.RelatesWithinSteps
        (fun a b : List Bool => a.length = g.numBits ∧ b.length = g.numBits ∧ g.adj a b = true)
        (List.ofFn u) (List.ofFn v) (2 ^ g.numBits) := by
  set R : List Bool → List Bool → Prop :=
    fun a b => a.length = g.numBits ∧ b.length = g.numBits ∧ g.adj a b = true
  constructor
  · rintro ⟨w⟩
    let p := w.toPath
    have hlen : p.val.length < 2 ^ g.numBits := by
      have hcard : Fintype.card (Fin g.numBits → Bool) = 2 ^ g.numBits := by
        simp [Fintype.card_bool]
      have hle := p.property.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, hcard] at hle
      omega
    have hwalk : ∀ {a b : Fin g.numBits → Bool} (q : g.toSimpleGraph.Walk a b),
        Relation.RelatesWithinSteps R (List.ofFn a) (List.ofFn b) q.length := by
      intro a b q
      induction q with
      | nil => exact ⟨0, Nat.zero_le _, .refl _⟩
      | @cons a b c hadj q ih =>
        rw [SimpleGraph.Walk.length_cons]
        have h1 : R (List.ofFn a) (List.ofFn b) := ⟨by simp, by simp, hadj.2⟩
        obtain ⟨k, hk, hpow⟩ := ih
        exact ⟨k + 1, by omega, Nat.add_comm 1 k ▸ (Relation.RelatesInSteps.single h1).trans hpow⟩
    exact (hwalk p.val).mono hlen.le
  · intro ⟨k, _, hpow⟩
    have hrt : Relation.ReflTransGen R (List.ofFn u) (List.ofFn v) :=
      Relation.RelatesWithinSteps.reflTransGen ⟨k, le_rfl, hpow⟩
    have hstep : ∀ {a b : List Bool}, Relation.ReflTransGen R a b →
        a.length = g.numBits →
        g.toSimpleGraph.Reachable (BitString.ofList g.numBits a)
          (BitString.ofList g.numBits b) := by
      intro a b h ha
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        have hadj : g.toSimpleGraph.Reachable (BitString.ofList g.numBits b)
            (BitString.ofList g.numBits c) := by
          by_cases heq : BitString.ofList g.numBits b = BitString.ofList g.numBits c
          · rw [heq]
          · refine SimpleGraph.Adj.reachable ⟨heq, ?_⟩
            rw [BitString.ofFn_ofList hbc.1, BitString.ofFn_ofList hbc.2.1]
            exact hbc.2.2
        exact ih.trans hadj
    simpa only [BitString.ofList_ofFn] using hstep hrt (by simp)

private theorem reach_eq_true_iff_reachable (g : SuccinctGraphInstance)
    {u v : List Bool} (hu : u.length = g.numBits) (hv : v.length = g.numBits) :
    reach g.adj g.numBits g.numBits u v = true ↔
      g.toSimpleGraph.Reachable (BitString.ofList g.numBits u)
        (BitString.ofList g.numBits v) := by
  rw [reach_iff hu hv, reachable_iff_relatesWithinSteps,
    BitString.ofFn_ofList hu, BitString.ofFn_ofList hv]

private theorem take_append_replicate_eq {w : List Bool} {n : ℕ} (h : w.length = n) :
    (w ++ List.replicate n false).take n = w := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem length_take_append_replicate (w : List Bool) (n : ℕ) :
    ((w ++ List.replicate n false).take n).length = n := by
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

/-- **`SuccinctSTConn` belongs to `PSPACE`** via Savitch's midpoint reachability algorithm
([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992], [Savitch1970]). -/
theorem SuccinctSTConn_mem_PSPACE : SuccinctSTConn ∈ PSPACE encSuccinctSTGraph := by
  have hwf : ComputableInPolyTime (fun a : SuccinctSTGraphInstance => decide a.WellFormed)
      encSuccinctSTGraph encBool := by
    have hwf' : ComputableInPolyTime (fun a : SuccinctSTGraphInstance =>
        decide a.graph.WellFormed && (decide (a.src.length = a.graph.numBits) &&
          decide (a.dst.length = a.graph.numBits))) encSuccinctSTGraph encBool := by
      polytime
    exact hwf'.of_enc_eq fun a => congrArg encBool <| by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      simp [SuccinctSTGraphInstance.WellFormed]
  have hP : {a : SuccinctSTGraphInstance |
      reach a.graph.adj a.graph.numBits a.graph.numBits
        ((a.src ++ List.replicate a.graph.numBits false).take a.graph.numBits)
        ((a.dst ++ List.replicate a.graph.numBits false).take a.graph.numBits) = true} ∈
      PSPACE encSuccinctSTGraph := by
    refine ⟨_, ComputableInPolySpace.reach
      (ComputableInPolySpace.of_polyTime (by polytime))
      (ComputableInPolySpace.of_polyTime (by polytime))
      (ComputableInPolySpace.of_polyTime (by polytime))
      (ComputableInPolySpace.of_polyTime (by polytime))
      (ComputableInPolySpace.of_polyTime (by polytime))
      fun a => ⟨length_take_append_replicate a.src a.graph.numBits,
        length_take_append_replicate a.dst a.graph.numBits⟩,
      fun _ => Iff.rfl⟩
  have hset : SuccinctSTConn = {a | a.WellFormed} ∩ {a |
      reach a.graph.adj a.graph.numBits a.graph.numBits
        ((a.src ++ List.replicate a.graph.numBits false).take a.graph.numBits)
        ((a.dst ++ List.replicate a.graph.numBits false).take a.graph.numBits) = true} := by
    ext a
    simp only [SuccinctSTConn, Set.mem_ofPred_eq, Set.mem_inter_iff]
    refine and_congr_right fun h => ?_
    rw [take_append_replicate_eq h.2.1, take_append_replicate_eq h.2.2,
      reach_eq_true_iff_reachable a.graph h.2.1 h.2.2]
  rw [hset]
  exact inter_mem_PSPACE (P_subset_PSPACE ⟨_, hwf, fun a => by simp⟩) hP

/-- **`SuccinctConn` belongs to `PSPACE`** by quantifying over target vertices and applying
Savitch's midpoint reachability algorithm ([PapadimitriouYannakakis1986],
[BalcazarLozanoToran1992], [Savitch1970]). -/
theorem SuccinctConn_mem_PSPACE : SuccinctConn ∈ PSPACE encSuccinctGraph := by
  let B : Set (SuccinctGraphInstance × List Bool) :=
    {p | reach p.1.adj p.1.numBits p.1.numBits (List.replicate p.1.numBits false)
      ((p.2 ++ List.replicate p.1.numBits false).take p.1.numBits) = false}
  have hB : B ∈ PSPACE (encProd encSuccinctGraph encBits) := by
    have hpos : {p : SuccinctGraphInstance × List Bool |
        reach p.1.adj p.1.numBits p.1.numBits (List.replicate p.1.numBits false)
          ((p.2 ++ List.replicate p.1.numBits false).take p.1.numBits) = true} ∈
        PSPACE (encProd encSuccinctGraph encBits) :=
      ⟨_, ComputableInPolySpace.reach
        (ComputableInPolySpace.of_polyTime (by polytime))
        (ComputableInPolySpace.of_polyTime (by polytime))
        (ComputableInPolySpace.of_polyTime (by polytime))
        (ComputableInPolySpace.of_polyTime (by polytime))
        (ComputableInPolySpace.of_polyTime (by polytime))
        fun p => ⟨List.length_replicate, length_take_append_replicate p.2 p.1.numBits⟩,
        fun _ => Iff.rfl⟩
    convert compl_mem_PSPACE hpos using 1
    ext p
    simp [B]
  have hcompl := compl_mem_PSPACE
    (setOf_exists_mem_PSPACE hB (encSuccinctGraph_numBits_polyTime .id'))
  have hwfP : {g : SuccinctGraphInstance | g.WellFormed} ∈ PSPACE encSuccinctGraph :=
    P_subset_PSPACE ⟨_, SuccinctGraphInstance.computableInPolyTime_wellFormed .id',
      fun g => by simp⟩
  have hset : SuccinctConn = {g | g.WellFormed} ∩
      ({g | ∃ w : List Bool, w.length = g.numBits ∧ (g, w) ∈ B})ᶜ := by
    ext g
    simp only [SuccinctConn, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists,
      not_and, B, Bool.not_eq_false]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hconn w hw
      rw [take_append_replicate_eq hw, reach_eq_true_iff_reachable g List.length_replicate hw]
      exact hconn.preconnected _ _
    · intro hall
      refine ⟨fun u v => ?_⟩
      have h0 : ∀ w : Fin g.numBits → Bool,
          g.toSimpleGraph.Reachable (BitString.ofList g.numBits (List.replicate g.numBits false))
            w := fun w => by
        have hw := hall (List.ofFn w) List.length_ofFn
        rw [take_append_replicate_eq List.length_ofFn,
          reach_eq_true_iff_reachable g List.length_replicate List.length_ofFn,
          BitString.ofList_ofFn] at hw
        exact hw
      exact (h0 u).symm.trans (h0 v)
  rw [hset]
  exact inter_mem_PSPACE hwfP hcompl

/-! ### 3. `PSPACE`-Hardness via Uniform Circuit Compilation of `SPACETM` -/

section PSPACEHardness

private abbrev SimCore : Type := SCfg × List ℕ × List (ℕ × ℕ) × Bool

private abbrev eSimCore : SimCore ↪ List Bool :=
  encProd eCfg (encProd (encList encUnary) (encProd eBounds encBool))

private def cfgDecoder : Decoder eCfg :=
  (Decoder.pair symDecoder (.pair .nat (.list tapeDecoder))).map
    (fun (s, ip, wt) => ⟨s, ip, wt⟩) (fun c => (c.state, c.inputPos, c.workTapes))
    (fun _ => rfl) (fun _ => rfl)

private def simCoreDecoder : Decoder eSimCore :=
  .pair cfgDecoder (.pair (.list .unary) (.pair (.list (.pair .unary .unary)) .bool))

private def coreOfState (st : SpaceLoopState) : SimCore :=
  (st.cfg, st.output, st.bounds, st.withinSpace)

private def stateOfCore (a : SPACETMInstance) (c : SimCore) : SpaceLoopState :=
  ⟨a.machine, a.input.map eBit, a.space, c.1, c.2.1, c.2.2.1, c.2.2.2⟩

private def coreInit (a : SPACETMInstance) : SimCore :=
  coreOfState (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))

private def coreStepRaw (a : SPACETMInstance) (c : SimCore) : SimCore :=
  coreOfState (spaceLoopStep (stateOfCore a c))

private theorem coreStepRaw_iterate (a : SPACETMInstance) (k : ℕ) :
    (coreStepRaw a)^[k] (coreInit a) =
      coreOfState (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0,
        a.space))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hfields :
        ∀ j, let st := spaceLoopStep^[j] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))
          st.desc = a.machine ∧ st.input = a.input.map eBit ∧ st.space = a.space := by
      intro j
      induction j with
      | zero => simp [spaceLoopInit]
      | succ j ihj =>
        rw [Function.iterate_succ_apply']
        dsimp only [spaceLoopStep]
        split_ifs <;> simpa using ihj
    obtain ⟨hd, hi, hs⟩ := hfields k
    dsimp only [coreStepRaw, coreOfState, stateOfCore]
    have hst_eq : SpaceLoopState.mk a.machine (a.input.map eBit) a.space
        (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).cfg
        (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).output
        (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))).bounds
        (spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0,
          a.space))).withinSpace =
        spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space)) := by
      cases h : spaceLoopStep^[k] (spaceLoopInit (a.machine, a.input.map eBit, 0, a.space))
      rw [h] at hd hi hs
      dsimp only at hd hi hs
      rw [← hd, ← hi, ← hs]
    rw [hst_eq]

private def coreAccepts (c : SimCore) : Bool :=
  decide (c.2.1 = [eBit true]) && c.2.2.2 && c.1.state.isNone

private theorem coreAccepts_iterate_iff (a : SPACETMInstance) :
    a ∈ SPACETM ↔ coreAccepts ((coreStepRaw a)^[2 ^ (a.cfgBudget + 1)] (coreInit a)) = true := by
  rw [SPACETM.mem_iff_accepts_clock, SPACETMInstance.accepts_iff_spaceBoundedUniversal,
    coreStepRaw_iterate]
  have hinit :
      spaceLoopInit (a.machine, a.input.map eBit, 2 ^ (a.cfgBudget + 1), a.space) =
        spaceLoopInit (a.machine, a.input.map eBit, 0, a.space) := rfl
  dsimp only [spaceBoundedUniversal, coreAccepts, coreOfState]
  rw [hinit]
  simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private def coreBound (a : SPACETMInstance) : ℕ :=
  1200 * ((eInS (a.machine, a.input.map eBit, 0, a.space)).length + 1) ^ 2

private theorem length_eSimCore_coreOfState_le (st : SpaceLoopState) :
    (eSimCore (coreOfState st)).length ≤ (eSpaceLoopState st).length := by
  enc_len [eSpaceLoopState_apply, eSimCore, coreOfState]

private theorem length_eSimCore_iterate_le (a : SPACETMInstance) (k : ℕ) :
    (eSimCore ((coreStepRaw a)^[k] (coreInit a))).length ≤ coreBound a := by
  rw [coreStepRaw_iterate]
  exact (length_eSimCore_coreOfState_le _).trans (length_eSpaceLoopState_iterate_le _ k)

private def coreStep (a : SPACETMInstance) (c : SimCore) : SimCore :=
  if decide ((eSimCore (coreStepRaw a c)).length ≤ coreBound a) then coreStepRaw a c else c

private theorem length_eSimCore_coreStep_le (a : SPACETMInstance) {c : SimCore}
    (hc : (eSimCore c).length ≤ coreBound a) :
    (eSimCore (coreStep a c)).length ≤ coreBound a := by
  unfold coreStep
  split_ifs with h
  · exact of_decide_eq_true h
  · exact hc

private theorem coreStep_iterate_eq_raw (a : SPACETMInstance) (k : ℕ) :
    (coreStep a)^[k] (coreInit a) = (coreStepRaw a)^[k] (coreInit a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hle := length_eSimCore_iterate_le a (k + 1)
    rw [Function.iterate_succ_apply'] at hle
    unfold coreStep
    rw [decide_eq_true hle]
    rfl

private def timeBits (a : SPACETMInstance) : ℕ := a.cfgBudget + 2
private def clockLimit (a : SPACETMInstance) : ℕ := 2 ^ (a.cfgBudget + 1)
private def coreWidth (a : SPACETMInstance) : ℕ := 2 * coreBound a + 1
private def vertexWidth (a : SPACETMInstance) : ℕ := 2 + timeBits a + coreWidth a

private def vAcc (a : SPACETMInstance) : List Bool :=
  false :: false :: List.replicate (timeBits a + coreWidth a) false

private def vRej (a : SPACETMInstance) : List Bool :=
  false :: true :: List.replicate (timeBits a + coreWidth a) false

private def encClocked (a : SPACETMInstance) (t : ℕ) (c : SimCore) : List Bool :=
  true :: false ::
    (BitString.lowBits (timeBits a) t ++ BitString.padWord (coreBound a) (eSimCore c))

private theorem length_vAcc (a : SPACETMInstance) : (vAcc a).length = vertexWidth a := by
  simp only [vAcc, vertexWidth, List.length_cons, List.length_replicate]
  omega

private theorem length_vRej (a : SPACETMInstance) : (vRej a).length = vertexWidth a := by
  simp only [vRej, vertexWidth, List.length_cons, List.length_replicate]
  omega

private theorem length_encClocked (a : SPACETMInstance) (t : ℕ) {c : SimCore}
    (hc : (eSimCore c).length ≤ coreBound a) :
    (encClocked a t c).length = vertexWidth a := by
  have hp := BitString.length_padWord hc
  simp only [encClocked, vertexWidth, coreWidth, List.length_cons, List.length_append,
    BitString.length_lowBits, hp]
  omega

private theorem vAcc_ne_vRej (a : SPACETMInstance) : vAcc a ≠ vRej a := by
  simp [vAcc, vRej]

private theorem encClocked_ne_vAcc (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    encClocked a t c ≠ vAcc a := by
  simp [encClocked, vAcc]

private theorem encClocked_ne_vRej (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    encClocked a t c ≠ vRej a := by
  simp [encClocked, vRej]

private def decodeTime (a : SPACETMInstance) (u : List Bool) : ℕ :=
  ofBits ((u.drop 2).take (timeBits a))

private def decodeCore (a : SPACETMInstance) (u : List Bool) : SimCore :=
  simCoreDecoder.decode (Cslib.Encoding.undelimit (u.drop (2 + timeBits a)))

private theorem decodeTime_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    (c : SimCore) : decodeTime a (encClocked a t c) = t := by
  unfold decodeTime encClocked
  simp only [List.drop_succ_cons, List.drop_zero,
    List.take_append_of_le_length (by simp : timeBits a ≤
      (BitString.lowBits (timeBits a) t).length),
    List.take_of_length_le (by simp : (BitString.lowBits (timeBits a) t).length ≤ timeBits a)]
  have hlt : t < 2 ^ timeBits a := by
    unfold clockLimit at ht
    unfold timeBits
    exact lt_of_le_of_lt ht (Nat.pow_lt_pow_right (by decide) (by omega))
  exact ofBits_lowBits hlt

private theorem decodeCore_encClocked (a : SPACETMInstance) (t : ℕ) (c : SimCore) :
    decodeCore a (encClocked a t c) = c := by
  unfold decodeCore encClocked
  have hdrop : (true :: false :: (BitString.lowBits (timeBits a) t ++
      BitString.padWord (coreBound a) (eSimCore c))).drop (2 + timeBits a) =
      BitString.padWord (coreBound a) (eSimCore c) := by
    change ((true :: false :: BitString.lowBits (timeBits a) t) ++
      BitString.padWord (coreBound a) (eSimCore c)).drop (2 + timeBits a) = _
    have hlen : (true :: false :: BitString.lowBits (timeBits a) t).length = 2 + timeBits a := by
      simp only [List.length_cons, BitString.length_lowBits]
      omega
    rw [← hlen, List.drop_left]
  rw [hdrop, BitString.padWord, undelimit_delimit_append, simCoreDecoder.decode_enc]

private def isCanonical (a : SPACETMInstance) (u : List Bool) : Bool :=
  let t := decodeTime a u
  let c := decodeCore a u
  decide (t ≤ clockLimit a) && decide (u = encClocked a t c) &&
    decide ((eSimCore c).length ≤ coreBound a)

private theorem isCanonical_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    {c : SimCore} (hc : (eSimCore c).length ≤ coreBound a) :
    isCanonical a (encClocked a t c) = true := by
  unfold isCanonical
  dsimp only
  rw [decodeTime_encClocked a ht c, decodeCore_encClocked a t c, decide_eq_true ht,
    decide_eq_true rfl, decide_eq_true hc]
  rfl

private theorem isCanonical_eq_true_iff (a : SPACETMInstance) (u : List Bool) :
    isCanonical a u = true ↔
      ∃ t c, t ≤ clockLimit a ∧ (eSimCore c).length ≤ coreBound a ∧ u = encClocked a t c := by
  constructor
  · intro h
    simp only [isCanonical, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨decodeTime a u, decodeCore a u, h.1.1, h.2, h.1.2⟩
  · rintro ⟨t, c, ht, hc, rfl⟩
    exact isCanonical_encClocked a ht hc

private def dirEdgeCanon (a : SPACETMInstance) (u v : List Bool) : Bool :=
  let t := decodeTime a u
  let c := decodeCore a u
  if decide (t < clockLimit a) then
    decide (v = encClocked a (t + 1) (coreStep a c))
  else
    if coreAccepts c then decide (v = vAcc a) else decide (v = vRej a)

private def dirEdge (withBridge : Bool) (a : SPACETMInstance) (u v : List Bool) : Bool :=
  (if isCanonical a u then
    dirEdgeCanon a u v
  else if decide (u = vAcc a) || decide (u = vRej a) then
    false
  else
    decide (v = vRej a)) ||
  (withBridge && decide (u = encClocked a 0 (coreInit a)) && decide (v = vRej a))

private def simEdge (withBridge : Bool) (a : SPACETMInstance) (u v : List Bool) : Bool :=
  dirEdge withBridge a u v || dirEdge withBridge a v u

/-! ### 4. Polynomial-Time Compilation of `simEdge` -/

private theorem computableInPolyTime_coreBound :
    ComputableInPolyTime coreBound encSPACETMInstance encUnary := by
  have := computableInPolyTime_map_eBit
  have hin : ComputableInPolyTime
      (fun a : SPACETMInstance => (a.machine, a.input.map eBit, (0 : ℕ), a.space))
      encSPACETMInstance eInS := by
    polytime
  have hlen : ComputableInPolyTime
      (fun a : SPACETMInstance => (eInS (a.machine, a.input.map eBit, 0, a.space)).length + 1)
      encSPACETMInstance encUnary := by
    have := (ComputableInPolyTime.encoding_length eInS).comp hin
    polytime
  have hsq : ComputableInPolyTime
      (fun a : SPACETMInstance =>
        ((eInS (a.machine, a.input.map eBit, 0, a.space)).length + 1) *
          ((eInS (a.machine, a.input.map eBit, 0, a.space)).length + 1))
      encSPACETMInstance encUnary := by
    polytime
  exact (ComputableInPolyTime.unary_mul' (.const 1200) hsq).of_enc_eq fun a => by
    simp [coreBound, sq]

private theorem computableInPolyTime_timeBits :
    ComputableInPolyTime timeBits encSPACETMInstance encUnary := by
  have := SPACETMInstance.computableInPolyTime_cfgBudget
  polytime [timeBits]

private theorem computableInPolyTime_clockLimit :
    ComputableInPolyTime clockLimit encSPACETMInstance encNat := by
  have h : ComputableInPolyTime (fun a : SPACETMInstance => a.cfgBudget + 1)
      encSPACETMInstance encUnary := by
    have := SPACETMInstance.computableInPolyTime_cfgBudget
    polytime
  exact ComputableInPolyTime.binary_two_pow.comp h

private theorem computableInPolyTime_coreWidth :
    ComputableInPolyTime coreWidth encSPACETMInstance encUnary := by
  have := computableInPolyTime_coreBound
  polytime [coreWidth]

private theorem computableInPolyTime_vertexWidth :
    ComputableInPolyTime vertexWidth encSPACETMInstance encUnary := by
  have := computableInPolyTime_timeBits
  have := computableInPolyTime_coreWidth
  polytime [vertexWidth]

private theorem computableInPolyTime_coreOfState :
    ComputableInPolyTime coreOfState eSpaceLoopState eSimCore := by
  have h1 := eSpaceLoopState_cfg_polyTime .id'
  have h2 := eSpaceLoopState_output_polyTime .id'
  have h3 := eSpaceLoopState_bounds_polyTime .id'
  have h4 := eSpaceLoopState_withinSpace_polyTime .id'
  polytime [coreOfState]

private theorem computableInPolyTime_coreInit :
    ComputableInPolyTime coreInit encSPACETMInstance eSimCore := by
  have := computableInPolyTime_map_eBit
  have := computableInPolyTime_spaceLoopInit
  have := computableInPolyTime_coreOfState
  polytime [coreInit]

private theorem computableInPolyTime_coreStep :
    ComputableInPolyTime (fun q : SPACETMInstance × SimCore => coreStep q.1 q.2)
      (encProd encSPACETMInstance eSimCore) eSimCore := by
  have hcb := computableInPolyTime_coreBound
  have := computableInPolyTime_map_eBit
  have := computableInPolyTime_spaceLoopStep
  have := computableInPolyTime_coreOfState
  have hst : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => stateOfCore q.1 q.2)
      (encProd encSPACETMInstance eSimCore) eSpaceLoopState :=
    eSpaceLoopState_mk_polyTime (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime)
  have hraw : ComputableInPolyTime (fun q : SPACETMInstance × SimCore => coreStepRaw q.1 q.2)
      (encProd encSPACETMInstance eSimCore) eSimCore := by
    unfold coreStepRaw
    polytime
  have hlen : ComputableInPolyTime
      (fun q : SPACETMInstance × SimCore => (eSimCore (coreStepRaw q.1 q.2)).length)
      (encProd encSPACETMInstance eSimCore) encUnary :=
    (ComputableInPolyTime.encoding_length eSimCore).comp hraw
  polytime [coreStep]

private theorem computableInPolyTime_encClocked :
    ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => encClocked q.1 q.2.1 q.2.2)
      (encProd encSPACETMInstance (encProd encNat eSimCore)) encBits := by
  have hcb := computableInPolyTime_coreBound
  have htb := computableInPolyTime_timeBits
  have hbits : ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => eSimCore q.2.2)
      (encProd encSPACETMInstance (encProd encNat eSimCore)) encBits :=
    (ComputableInPolyTime.of_eq (encIn := eSimCore) (encOut := encBits) fun _ => rfl).comp
      (by polytime)
  have hpad : ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => BitString.padWord (coreBound q.1) (eSimCore q.2.2))
      (encProd encSPACETMInstance (encProd encNat eSimCore)) encBits :=
    ComputableInPolyTime.bitsPadWord (by polytime) hbits
  have hlow : ComputableInPolyTime
      (fun q : SPACETMInstance × ℕ × SimCore => BitString.lowBits (timeBits q.1) q.2.1)
      (encProd encSPACETMInstance (encProd encNat eSimCore)) encBits :=
    ComputableInPolyTime.bitsLow (by polytime) (by polytime)
  polytime [encClocked]

private theorem computableInPolyTime_vAcc :
    ComputableInPolyTime vAcc encSPACETMInstance encBits := by
  have := computableInPolyTime_timeBits
  have := computableInPolyTime_coreWidth
  polytime [vAcc]

private theorem computableInPolyTime_vRej :
    ComputableInPolyTime vRej encSPACETMInstance encBits := by
  have := computableInPolyTime_timeBits
  have := computableInPolyTime_coreWidth
  polytime [vRej]

private theorem computableInPolyTime_decodeTime :
    ComputableInPolyTime (fun q : SPACETMInstance × List Bool => decodeTime q.1 q.2)
      (encProd encSPACETMInstance encBits) encNat := by
  have := computableInPolyTime_timeBits
  have := Decoder.nat.computableInPolyTime
  polytime [decodeTime]

private theorem computableInPolyTime_decodeCore :
    ComputableInPolyTime (fun q : SPACETMInstance × List Bool => decodeCore q.1 q.2)
      (encProd encSPACETMInstance encBits) eSimCore := by
  have := computableInPolyTime_timeBits
  have := simCoreDecoder.computableInPolyTime
  polytime [decodeCore]

private theorem computableInPolyTime_simEdge (withBridge : Bool) :
    ComputableInPolyTime (fun p : SPACETMInstance × List Bool =>
      [simEdge withBridge p.1
        (p.2.take (vertexWidth p.1))
        ((p.2.drop (vertexWidth p.1)).take (vertexWidth p.1))])
      (encProd encSPACETMInstance encBits) encBits := by
  have := computableInPolyTime_coreBound
  have := computableInPolyTime_clockLimit
  have := computableInPolyTime_vertexWidth
  have := computableInPolyTime_coreInit
  have := computableInPolyTime_coreStep
  have := computableInPolyTime_encClocked
  have := computableInPolyTime_vAcc
  have := computableInPolyTime_vRej
  have := computableInPolyTime_decodeTime
  have := computableInPolyTime_decodeCore
  have hlenCore : ComputableInPolyTime (fun c : SimCore => (eSimCore c).length) eSimCore encUnary :=
    ComputableInPolyTime.encoding_length eSimCore
  have hacc : ComputableInPolyTime coreAccepts eSimCore encBool := by
    have hisNone : ComputableInPolyTime (fun o : Option ℕ => o.isNone) eSym encBool :=
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome .id')).of_enc_eq
        fun o => by cases o <;> rfl
    have hstate := eCfg_state_polyTime (by polytime :
      ComputableInPolyTime (fun c : SimCore => c.1) eSimCore eCfg)
    polytime [coreAccepts]
  have hcan : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool => isCanonical q.1 q.2)
      (encProd encSPACETMInstance encBits) encBool := by
    polytime [isCanonical]
  have hcanon : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool × List Bool => dirEdgeCanon q.1 q.2.1 q.2.2)
      (encProd encSPACETMInstance (encProd encBits encBits)) encBool := by
    polytime [dirEdgeCanon]
  have hdir : ComputableInPolyTime
      (fun q : SPACETMInstance × List Bool × List Bool => dirEdge withBridge q.1 q.2.1 q.2.2)
      (encProd encSPACETMInstance (encProd encBits encBits)) encBool := by
    polytime [dirEdge]
  polytime [simEdge]

private theorem exists_simCircuitFamily (withBridge : Bool) :
    ∃ cs : (a : SPACETMInstance) → Circuit Boolean.signature (2 * vertexWidth a) 1,
      ComputableInPolyTime (fun a => (cs a).code) encSPACETMInstance Boolean.encCode ∧
      ∀ a (u v : List Bool), u.length = vertexWidth a → v.length = vertexWidth a →
        (cs a).eval Boolean.interpretation (BitString.ofList (2 * vertexWidth a) (u ++ v)) 0 =
          simEdge withBridge a u v := by
  have hvw := computableInPolyTime_vertexWidth
  have h2w : ComputableInPolyTime (fun a : SPACETMInstance => 2 * vertexWidth a)
      encSPACETMInstance encUnary := by
    polytime
  obtain ⟨cs, hcode, hsem⟩ := CircuitValue.exists_uniformCircuitFamily
    h2w (.const 1) (computableInPolyTime_simEdge withBridge)
  refine ⟨cs, hcode, fun a u v hu hv => ?_⟩
  have hlen : (u ++ v).length = 2 * vertexWidth a := by
    simp only [List.length_append, hu, hv]
    omega
  rw [hsem a (BitString.ofList (2 * vertexWidth a) (u ++ v)) 0, BitString.ofFn_ofList hlen]
  have htake : (u ++ v).take (vertexWidth a) = u := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : ((u ++ v).drop (vertexWidth a)).take (vertexWidth a) = v := by
    rw [List.drop_append_of_le_length (by omega), ← hu, List.drop_length, List.nil_append,
      List.take_of_length_le (by omega)]
  simp [htake, hdrop]

/-! ### 5. Invariant and Reachability Proofs -/

private def invR (a : SPACETMInstance) (u : List Bool) : Bool :=
  if isCanonical a u then
    let t := decodeTime a u
    let c := decodeCore a u
    coreAccepts ((coreStep a)^[clockLimit a - t] c)
  else
    decide (u = vAcc a)

private theorem invR_vAcc (a : SPACETMInstance) : invR a (vAcc a) = true := by
  have hnc : isCanonical a (vAcc a) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨t, c, -, -, heq⟩ := (isCanonical_eq_true_iff a (vAcc a)).mp h
    exact encClocked_ne_vAcc a t c heq.symm
  simp [invR, hnc]

private theorem invR_vRej (a : SPACETMInstance) : invR a (vRej a) = false := by
  have hnc : isCanonical a (vRej a) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨t, c, -, -, heq⟩ := (isCanonical_eq_true_iff a (vRej a)).mp h
    exact encClocked_ne_vRej a t c heq.symm
  simp [invR, hnc, (vAcc_ne_vRej a).symm]

private theorem invR_encClocked (a : SPACETMInstance) {t : ℕ} (ht : t ≤ clockLimit a)
    {c : SimCore} (hc : (eSimCore c).length ≤ coreBound a) :
    invR a (encClocked a t c) = coreAccepts ((coreStep a)^[clockLimit a - t] c) := by
  simp [invR, isCanonical_encClocked a ht hc, decodeTime_encClocked a ht c,
    decodeCore_encClocked a t c]

private theorem decodeTime_eq_of_isCanonical_not_lt {a : SPACETMInstance} {u : List Bool}
    (hcan : isCanonical a u = true) (hlt : ¬decide (decodeTime a u < clockLimit a) = true) :
    decodeTime a u = clockLimit a := by
  have hnot : ¬decodeTime a u < clockLimit a := fun h => hlt (decide_eq_true h)
  obtain ⟨t, c, ht', _, rfl⟩ := (isCanonical_eq_true_iff a u).mp hcan
  rw [decodeTime_encClocked a ht' c] at hnot ⊢
  omega

private theorem invR_preserved_dirEdge {withBridge : Bool} {a : SPACETMInstance}
    (hrej : withBridge = false ∨ a ∉ SPACETM) {u v : List Bool}
    (h : dirEdge withBridge a u v = true) : invR a u = invR a v := by
  simp only [dirEdge, Bool.or_eq_true] at h
  rcases h with hmain | hbr
  · simp only [dirEdgeCanon] at hmain
    split_ifs at hmain with hcan hlt hacc
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      obtain ⟨t, c, ht', hc', rfl⟩ := (isCanonical_eq_true_iff a u).mp hcan
      have hdt := decodeTime_encClocked a ht' c
      have hdc := decodeCore_encClocked a t c
      have hlt' : t < clockLimit a := by
        rw [← hdt]
        exact of_decide_eq_true hlt
      rw [hdt, hdc, invR_encClocked a (by omega) (length_eSimCore_coreStep_le a hc'),
        invR_encClocked a ht' hc',
        show clockLimit a - t = (clockLimit a - (t + 1)) + 1 by omega,
        Function.iterate_succ_apply]
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have ht := decodeTime_eq_of_isCanonical_not_lt hcan hlt
      rw [invR_vAcc]
      simp only [invR, hcan, ↓reduceIte, ht, Nat.sub_self, Function.iterate_zero, id_eq, hacc]
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have ht := decodeTime_eq_of_isCanonical_not_lt hcan hlt
      rw [invR_vRej]
      simp only [invR, hcan, ↓reduceIte, ht, Nat.sub_self, Function.iterate_zero, id_eq]
      exact Bool.eq_false_iff.mpr hacc
    · obtain ⟨rfl⟩ := of_decide_eq_true hmain
      have hnotAcc : u ≠ vAcc a := by
        rintro rfl
        simp_all
      rw [invR_vRej]
      simp [invR, hcan, hnotAcc]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
    obtain ⟨⟨hwb, rfl⟩, rfl⟩ := hbr
    have hnot : a ∉ SPACETM := hrej.resolve_left (by simp [hwb])
    rw [invR_vRej,
      invR_encClocked a (Nat.zero_le _) (by simpa using length_eSimCore_iterate_le a 0),
      Nat.sub_zero, coreStep_iterate_eq_raw]
    rw [coreAccepts_iterate_iff] at hnot
    exact Bool.eq_false_iff.mpr hnot

private theorem invR_eq_of_reachable {withBridge : Bool} {g : SuccinctGraphInstance}
    {a : SPACETMInstance} (hw : g.numBits = vertexWidth a)
    (hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      g.adj u v = simEdge withBridge a u v)
    (hrej : withBridge = false ∨ a ∉ SPACETM)
    {x y : Fin g.numBits → Bool} (hreach : g.toSimpleGraph.Reachable x y) :
    invR a (List.ofFn x) = invR a (List.ofFn y) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons x y z hxy _ ih =>
    have hsim : simEdge withBridge a (List.ofFn x) (List.ofFn y) = true := by
      rw [← hadj _ _ (by simp [hw]) (by simp [hw])]
      exact hxy.2
    rcases (Bool.or_eq_true _ _).mp hsim with h1 | h2
    · exact (invR_preserved_dirEdge hrej h1).trans ih
    · exact (invR_preserved_dirEdge hrej h2).symm.trans ih

private theorem reachable_of_dirEdge {withBridge : Bool}
    {g : SuccinctGraphInstance} {a : SPACETMInstance} (hw : g.numBits = vertexWidth a)
    (hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      g.adj u v = simEdge withBridge a u v)
    {u v : List Bool} (hu : u.length = vertexWidth a) (hv : v.length = vertexWidth a)
    (he : dirEdge withBridge a u v = true) :
    g.toSimpleGraph.Reachable (BitString.ofList g.numBits u) (BitString.ofList g.numBits v) := by
  by_cases heq : BitString.ofList g.numBits u = BitString.ofList g.numBits v
  · rw [heq]
  · refine SimpleGraph.Adj.reachable ⟨heq, ?_⟩
    rw [BitString.ofFn_ofList (hw ▸ hu), BitString.ofFn_ofList (hw ▸ hv), hadj u v hu hv]
    simp [simEdge, he]

private theorem canonical_reaches_final {withBridge : Bool}
    {g : SuccinctGraphInstance} {a : SPACETMInstance} (hw : g.numBits = vertexWidth a)
    (hadj : ∀ u v, u.length = vertexWidth a → v.length = vertexWidth a →
      g.adj u v = simEdge withBridge a u v) :
    ∀ (d t : ℕ) (c : SimCore), t + d = clockLimit a →
      (eSimCore c).length ≤ coreBound a →
      g.toSimpleGraph.Reachable
        (BitString.ofList g.numBits (encClocked a t c))
        (BitString.ofList g.numBits
          (if coreAccepts ((coreStep a)^[d] c) then vAcc a else vRej a)) := by
  intro d
  induction d with
  | zero =>
    intro t c ht hc
    have ht' : t = clockLimit a := by omega
    subst ht'
    have hdir : dirEdge withBridge a (encClocked a (clockLimit a) c)
        (if coreAccepts c then vAcc a else vRej a) = true := by
      simp only [dirEdge, dirEdgeCanon, isCanonical_encClocked a le_rfl hc, ↓reduceIte,
        decodeTime_encClocked a le_rfl c, decodeCore_encClocked a (clockLimit a) c,
        lt_irrefl, decide_false, Bool.false_eq_true]
      split_ifs <;> simp
    have hvlen : (if coreAccepts c then vAcc a else vRej a).length = vertexWidth a := by
      split_ifs <;> simp [length_vAcc, length_vRej]
    simp only [Function.iterate_zero, id_eq]
    exact reachable_of_dirEdge hw hadj (length_encClocked a _ hc) hvlen hdir
  | succ d ih =>
    intro t c ht hc
    have htlt : t < clockLimit a := by omega
    have hstep_dir : dirEdge withBridge a (encClocked a t c)
        (encClocked a (t + 1) (coreStep a c)) = true := by
      simp [dirEdge, dirEdgeCanon, isCanonical_encClocked a htlt.le hc,
        decodeTime_encClocked a htlt.le c, decodeCore_encClocked a t c, htlt]
    have h1 := reachable_of_dirEdge hw hadj (length_encClocked a t hc)
      (length_encClocked a (t + 1) (length_eSimCore_coreStep_le a hc)) hstep_dir
    have h2 := ih (t + 1) (coreStep a c) (by omega) (length_eSimCore_coreStep_le a hc)
    rw [Function.iterate_succ_apply]
    exact h1.trans h2

private theorem exists_simGraph (withBridge : Bool) :
    ∃ f : SPACETMInstance → SuccinctGraphInstance,
      ComputableInPolyTime f encSPACETMInstance encSuccinctGraph ∧
      (∀ a, (f a).numBits = vertexWidth a) ∧
      (∀ a, (f a).WellFormed) ∧
      ∀ a u v, u.length = vertexWidth a → v.length = vertexWidth a →
        (f a).adj u v = simEdge withBridge a u v := by
  obtain ⟨cs, hcode, hsem⟩ := exists_simCircuitFamily withBridge
  have hvw := computableInPolyTime_vertexWidth
  have h2w : ComputableInPolyTime (fun a : SPACETMInstance => 2 * vertexWidth a)
      encSPACETMInstance encUnary := by
    polytime
  have hcirc : ComputableInPolyTime
      (fun a : SPACETMInstance => (⟨2 * vertexWidth a, cs a⟩ : Σ m, Circuit Boolean.signature m 1))
      encSPACETMInstance (Boolean.encCircuit 1) :=
    (by polytime : ComputableInPolyTime (fun a => (2 * vertexWidth a, (cs a).code))
      encSPACETMInstance (encProd encUnary Boolean.encCode)).of_enc_eq fun _ => rfl
  refine ⟨fun a => ⟨vertexWidth a, ⟨2 * vertexWidth a, cs a⟩⟩,
    encSuccinctGraph_mk_polyTime hvw hcirc, fun _ => rfl, fun _ => rfl, fun a u v hu hv => ?_⟩
  have hraw : (SuccinctGraphInstance.mk (vertexWidth a) ⟨2 * vertexWidth a, cs a⟩).rawAdj u v =
      simEdge withBridge a u v := by
    simp only [SuccinctGraphInstance.rawAdj, take_append_replicate_eq hu,
      take_append_replicate_eq hv]
    exact hsem a u v hu hv
  have hraw' : (SuccinctGraphInstance.mk (vertexWidth a) ⟨2 * vertexWidth a, cs a⟩).rawAdj v u =
      simEdge withBridge a v u := by
    simp only [SuccinctGraphInstance.rawAdj, take_append_replicate_eq hu,
      take_append_replicate_eq hv]
    exact hsem a v u hv hu
  simp [SuccinctGraphInstance.adj, hraw, hraw', simEdge, Bool.or_comm]

/-- **`SuccinctSTConn` is `PSPACE`-hard** by polynomial-time many-one reduction from `SPACETM`
([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992]). -/
theorem SuccinctSTConn_pspaceHard : PSPACEHard encSuccinctSTGraph SuccinctSTConn := by
  apply SPACETM.pspaceComplete.2.trans
  obtain ⟨g, hg, hnum, hwf, hadj⟩ := exists_simGraph false
  have := computableInPolyTime_coreInit
  have := computableInPolyTime_encClocked
  have := computableInPolyTime_vAcc
  let f (a : SPACETMInstance) : SuccinctSTGraphInstance :=
    ⟨g a, encClocked a 0 (coreInit a), vAcc a⟩
  refine ⟨f, by polytime [f], fun a => ?_⟩
  have hinitLen : (eSimCore (coreInit a)).length ≤ coreBound a := by
    simpa using length_eSimCore_iterate_le a 0
  have hst_wf : (f a).WellFormed :=
    ⟨hwf a, (length_encClocked a 0 hinitLen).trans (hnum a).symm,
      (length_vAcc a).trans (hnum a).symm⟩
  simp only [SuccinctSTConn, Set.mem_ofPred_eq, hst_wf, true_and]
  constructor
  · intro ha
    have hreach := canonical_reaches_final (withBridge := false) (hnum a) (hadj a)
      (clockLimit a) 0 (coreInit a) (zero_add _) hinitLen
    have hacc : coreAccepts ((coreStep a)^[clockLimit a] (coreInit a)) = true := by
      rw [coreStep_iterate_eq_raw]
      exact (coreAccepts_iterate_iff a).mp ha
    simpa [f, hacc] using hreach
  · intro hreach
    have heq := invR_eq_of_reachable (hnum a) (hadj a) (Or.inl rfl) hreach
    rw [BitString.ofFn_ofList ((length_encClocked a 0 hinitLen).trans (hnum a).symm),
      BitString.ofFn_ofList ((length_vAcc a).trans (hnum a).symm),
      invR_encClocked a (Nat.zero_le _) hinitLen, invR_vAcc,
      Nat.sub_zero, coreStep_iterate_eq_raw] at heq
    exact (coreAccepts_iterate_iff a).mpr heq

/-- **`SuccinctConn` is `PSPACE`-hard** by polynomial-time many-one reduction from `SPACETM`
([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992]). -/
theorem SuccinctConn_pspaceHard : PSPACEHard encSuccinctGraph SuccinctConn := by
  apply SPACETM.pspaceComplete.2.trans
  obtain ⟨f, hf, hnum, hwf, hadj⟩ := exists_simGraph true
  refine ⟨f, hf, fun a => ?_⟩
  have hinitLen : (eSimCore (coreInit a)).length ≤ coreBound a := by
    simpa using length_eSimCore_iterate_le a 0
  simp only [SuccinctConn, Set.mem_ofPred_eq, hwf a, true_and]
  constructor
  · intro ha
    have hbridge := reachable_of_dirEdge (hnum a) (hadj a)
      (length_encClocked a 0 hinitLen) (length_vRej a) (by simp [dirEdge])
    have haccReach := canonical_reaches_final (withBridge := true) (hnum a) (hadj a)
      (clockLimit a) 0 (coreInit a) (zero_add _) hinitLen
    have hacc : coreAccepts ((coreStep a)^[clockLimit a] (coreInit a)) = true := by
      rw [coreStep_iterate_eq_raw]
      exact (coreAccepts_iterate_iff a).mp ha
    simp only [hacc, ↓reduceIte] at haccReach
    have hAccRej := haccReach.symm.trans hbridge
    have hall : ∀ u : Fin (f a).numBits → Bool,
        (f a).toSimpleGraph.Reachable u (BitString.ofList (f a).numBits (vRej a)) := fun u => by
      by_cases hcan : isCanonical a (List.ofFn u) = true
      · obtain ⟨t, c, ht, hc, heq⟩ := (isCanonical_eq_true_iff a (List.ofFn u)).mp hcan
        have hstep := canonical_reaches_final (withBridge := true) (hnum a) (hadj a)
          (clockLimit a - t) t c (by omega) hc
        rw [← heq, BitString.ofList_ofFn] at hstep
        split_ifs at hstep
        · exact hstep.trans hAccRej
        · exact hstep
      · by_cases hA : List.ofFn u = vAcc a
        · rw [← BitString.ofList_ofFn u, hA]
          exact hAccRej
        · by_cases hR : List.ofFn u = vRej a
          · rw [← BitString.ofList_ofFn u, hR]
          · have hdir : dirEdge true a (List.ofFn u) (vRej a) = true := by
              simp [dirEdge, Bool.eq_false_iff.mpr hcan, hA, hR]
            simpa only [BitString.ofList_ofFn] using
              reachable_of_dirEdge (hnum a) (hadj a) (by simp [hnum a]) (length_vRej a) hdir
    exact ⟨fun u v => (hall u).trans (hall v).symm⟩
  · intro hconn
    by_contra hnot
    have hAR := invR_eq_of_reachable (hnum a) (hadj a) (Or.inr hnot) (hconn.preconnected
      (BitString.ofList (f a).numBits (vAcc a))
      (BitString.ofList (f a).numBits (vRej a)))
    rw [BitString.ofFn_ofList ((length_vAcc a).trans (hnum a).symm),
      BitString.ofFn_ofList ((length_vRej a).trans (hnum a).symm),
      invR_vAcc, invR_vRej] at hAR
    simp at hAR

end PSPACEHardness

/-! ### 6. `PSPACE`-Completeness Theorems -/

/-- **Undirected succinct graph `st`-connectivity is `PSPACE`-complete** under polynomial-time
many-one reductions ([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992], [Savitch1970]). -/
theorem SuccinctSTConn_pspaceComplete : PSPACEComplete encSuccinctSTGraph SuccinctSTConn :=
  ⟨SuccinctSTConn_mem_PSPACE, SuccinctSTConn_pspaceHard⟩

/-- **Undirected succinct graph connectivity is `PSPACE`-complete** under polynomial-time many-one
reductions ([PapadimitriouYannakakis1986], [BalcazarLozanoToran1992], [Savitch1970]). -/
theorem SuccinctConn_pspaceComplete : PSPACEComplete encSuccinctGraph SuccinctConn :=
  ⟨SuccinctConn_mem_PSPACE, SuccinctConn_pspaceHard⟩

end Cslib.Complexity
