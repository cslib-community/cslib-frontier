/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.MapLines
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Complexity.Classes.Oracle.WitnessBit
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Formula
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Succinct
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Rooted
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PowClog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Treewidth Circuit Separators and `NETH`/`NSETH` `E^NP` Circuit Lower Bounds

This module formalizes:

1. **Circuit gate-dependency graphs, canonical treewidth, and Duffin-TTSP circuits:**
   `Cslib.Complexity.gateGraph`, `Cslib.Complexity.HasTreewidthLe` (reusing canonical
   `SimpleGraph.treewidth` on the undirected graph of gates only, excluding input nodes),
   Duffin two-terminal series-parallel (TTSP) graphs `Cslib.Complexity.SeriesParallelSpec` /
   `Cslib.Complexity.IsSeriesParallel` with the proved treewidth bound
   `IsSeriesParallel.treewidth_le_two`, and the linear-size circuit classes `LinearSize`,
   `BoundedTreewidthLinearSize`, and `SeriesParallelLinearSize` (Duffin-TTSP gate graphs,
   distinct from Valiant's series-parallel DAG class [Valiant1977]).
2. **Bounded-treewidth graph and circuit separator lemmas (proved directly from
   `NiceTreeDecomposition`):**
   `Cslib.Complexity.exists_treewidth_separator_cut` proves directly from `NiceTreeDecomposition`
   (a standard undirected bounded-treewidth separator argument, not attributed to [Valiant1977],
   since `SimpleGraph.treewidth` postdates Valiant 1977) that every finite graph of treewidth at
   most `tw` admits a vertex separator `Cut` of size at most `(|V| / (L + 1)) * (tw + 1)` splitting
   the remainder into connected components of size at most `2 * L`;
   `Cslib.Complexity.exists_circuit_treewidth_separator` lifts this to fan-in-`≤ 2` circuits,
   bounding every gate's backward cone by `2 * L`, residual boundary dependencies by `4 * L + 1`,
   and cut-gate check dependencies by `8 * L + 2`. This undirected treewidth separator powers the
   bounded-treewidth and Duffin-TTSP `¬NSETH` lower bounds below; it does **not** replace
   Valiant's directed path-depth separator [Valiant1977] for general Valiant series-parallel
   circuits (see Model boundary 2 below).
3. **Conditional `NTIME` simulation steps, CGIMPS16 Theorem 1(1), and bounded-treewidth /
   Duffin-TTSP `¬NSETH` `E^NP` lower bounds:**
   using a bit-packed relabeling of the quasilinear succinct 3-CNF Cook–Levin reduction
   (`Cslib.Complexity.CookLevin.Quasilinear`) and native
   `MultiTapeTM` verifiers, any language
   `H ∈ NTIME(2 ^ n)` whose canonical `E^NP` witness language has linear-size (respectively
   bounded-treewidth linear-size) circuits falls strictly below `NTIME(2 ^ n)` whenever `3`-SAT is
   in co-nondeterministic subexponential time (`¬NETH`) (respectively every `k`-SAT is in
   `coNTIME(2 ^ ((1 - ε) * n))`, `¬NSETH`). Pairing these simulation steps with Žák's fine
   nondeterministic exponential hierarchy (`exists_NTIME_two_pow_div_pow_ssubset`) yields:
   - `exists_mem_ENP_notMem_linearSize_of_not_NETH`:
     [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (1) (exact section/page
     unverified against primary PDF), `¬NETH → E^NP ⊄ SIZE(O(n))`,
   - `exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH`: a bounded-treewidth
     `¬NSETH` lower bound (analogue after
     [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2), exact section/page
     unverified against primary PDF) for arbitrary constant undirected gate-graph treewidth `tw`
     (`¬NSETH → ∃ L ∈ E^NP, ∀ tw, L ∉ SIZE_{tw}(O(n))`), specializing at `tw = 2` to Duffin-TTSP
     gate graphs (`exists_mem_ENP_notMem_seriesParallelLinearSize_of_not_NSETH`). Neither `¬NSETH`
     theorem proves full [Valiant1977] / [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
     Theorem 1 part (2) for Valiant series-parallel circuits, which remains open.

**Model boundaries relative to CGIMPS16 and Valiant (1977).**
1. `gateGraph` / `HasTreewidthLe` is built on **gates only** (`Fin C.size`, inputs excluded),
   whereas [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] and [Valiant1977] include input
   nodes. Excluding inputs can only reduce undirected `SimpleGraph.treewidth` (and preserves
   Duffin-TTSP subgraph membership), so for constant undirected treewidth and Duffin-TTSP gate
   graphs the lower bounds proved here are at least as strong as bounds on the full input+gate
   undirected graph.
2. **Duffin-TTSP / bounded-treewidth vs. Valiant series-parallel (full CGIMPS16 Theorem 1(2)
   remains open):** `IsSeriesParallel` means injective homomorphism into a Duffin two-terminal
   series-parallel (TTSP) graph (`SeriesParallelSpec`, undirected `treewidth ≤ 2`), and
   `BoundedTreewidthLinearSize I tw` requires constant undirected gate-graph `treewidth ≤ tw`.
   By contrast, [Valiant1977] and [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1
   part (2) define Valiant series-parallel (VSP) circuits via a *not-necessarily-injective* level
   labeling `ℓ : V → ℕ` with `(u, v) ∈ E → ℓ(u) < ℓ(v)` and no crossing wires
   `ℓ(u) < ℓ(u') < ℓ(v) < ℓ(v')`. Because `ℓ` need not be injective, Valiant SP does **not**
   imply outerplanarity or `treewidth ≤ 2`: every synchronous layered circuit (`ℓ(v) = ℓ(u) + 1`)
   is Valiant SP. Concretely, a 16-gate synchronous VSP circuit on `n = 4` inputs contains a `K₄`
   minor in `gateGraph` (`treewidth ≥ 3 > 2`, outside `IsSeriesParallel`), and a linear-size
   (`< 2 n` gates) synchronous `1`-subdivision of `K_{⌊√n⌋}` plus a binary OR tree is Valiant SP
   yet has `gateGraph` treewidth `≥ ⌊√n⌋ - 1 → ∞`. Hence linear-size Valiant SP circuits are
   neither contained in `SeriesParallelLinearSize` (`tw ≤ 2`) nor in
   `BoundedTreewidthLinearSize I tw` for any fixed `tw`; full [Valiant1977] /
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) requires Valiant's
   directed path-depth separator and remains open.

**Premise status.** `¬NETH` and `¬NSETH` follow immediately from
`Cslib.Complexity.CountingNativeEndpoint.not_ETH` and
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` paired with `ETH_of_NETH` and `SETH_of_NSETH`
(through the in-repo fast-counting `¬ETH` chain for [OpenAI2026ETH], which is kernel-checked here
but non-peer-reviewed). Because `¬NETH` and `¬NSETH` are the *antecedents* (not the consequents)
of CGIMPS16 Theorem 1(1) and the bounded-treewidth / Duffin-TTSP `¬NSETH` theorems below, pairing
these conditional implications with those theorems yields unconditional `E^NP` circuit lower-bound
statements; those unconditional statements are open problems in the literature, are not results of
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], and are only as reliable as that
non-peer-reviewed root (the conditional implications proved here do not depend on it).

## Main definitions

* `Cslib.Complexity.gateGraph`: undirected gate-dependency graph of a circuit on `Fin C.size`
  (gates only, inputs excluded).
* `Cslib.Complexity.HasTreewidthLe`: canonical treewidth bound `(gateGraph C).treewidth ≤ tw`.
* `Cslib.Complexity.SeriesParallelSpec`, `Cslib.Complexity.IsSeriesParallel`: Duffin two-terminal
  series-parallel (TTSP) graphs and their subgraphs (`treewidth ≤ 2`, distinct from Valiant SP).
* `Cslib.Complexity.LinearSize`, `Cslib.Complexity.BoundedTreewidthLinearSize`,
  `Cslib.Complexity.SeriesParallelLinearSize`: linear-size, constant-treewidth linear-size, and
  Duffin-TTSP (`tw ≤ 2`) linear-size circuit classes.
* `Cslib.Complexity.backwardCone`, `Cslib.Complexity.residualWireDep`,
  `Cslib.Complexity.gateCheckWireDep`: backward gate cones and cut-bounded dependency sets.

## Main results

* `Cslib.Complexity.SeriesParallelSpec.treewidth_le_two`,
  `Cslib.Complexity.IsSeriesParallel.treewidth_le_two`: every Duffin-TTSP graph or subgraph has
  canonical treewidth at most `2`.
* `Cslib.Complexity.seriesParallelLinearSize_subset_boundedTreewidthLinearSize`: Duffin-TTSP
  linear-size circuits embed into `BoundedTreewidthLinearSize I 2`.
* `Cslib.Complexity.exists_treewidth_separator_cut`,
  `Cslib.Complexity.exists_circuit_treewidth_separator`: standard undirected bounded-treewidth
  separator lemmas for finite graphs and fan-in-`≤ 2` circuits (proved directly from
  `NiceTreeDecomposition`; does not replace Valiant's directed path-depth separator [Valiant1977]
  for general Valiant SP circuits).
* `Cslib.Complexity.exists_mem_ENP_notMem_linearSize_of_not_NETH`,
  `Cslib.Complexity.exists_mem_ENP_notMem_deMorgan_linearSize_of_not_NETH`:
  [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (1) (exact section/page
  unverified against primary PDF): `¬NETH → E^NP ⊄ SIZE(O(n))` on full-binary and De Morgan
  circuits.
* `Cslib.Complexity.exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH`:
  bounded-treewidth `¬NSETH` lower bound (analogue after
  [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2), exact section/page
  unverified against primary PDF) for every constant undirected gate-graph treewidth `tw`
  (`¬NSETH → ∃ L ∈ E^NP, ∀ tw, L ∉ SIZE_{tw}(O(n))`; does not subsume Valiant SP circuits).
* `Cslib.Complexity.exists_mem_ENP_notMem_seriesParallelLinearSize_of_not_NSETH`:
  Duffin-TTSP (`tw ≤ 2`) `¬NSETH` lower bound (specializing the bounded-treewidth theorem at
  `tw = 2`; does not prove full [Valiant1977] /
  [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) for Valiant SP circuits,
  which remains open).

## References

* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, Theorem 1
  (exact section/page unverified against primary PDF; Theorem 1 part (1) formalized here; full
  Valiant series-parallel Theorem 1 part (2) remains open).
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977], MFCS 1977
  (exact section/page unverified against primary PDF; cited for Valiant's series-parallel circuit
  class and directed path-depth separator, which are not subsumed by the undirected
  bounded-treewidth / Duffin-TTSP separator proved here).
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010],
  Lemma 3.2 (exact section/page unverified against primary PDF).
* [S. Žák, *A Turing machine time hierarchy*][Zak1983].
* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (non-peer-reviewed
  manuscript; referenced only in premise-status notes).
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL SimpleGraph

/-! ### Part 1: Circuit gate graph, canonical treewidth, and Duffin-TTSP circuits -/

section GateGraphAndSeriesParallel

/-- Undirected gate-dependency graph of a circuit `C : Circuit σ n m` on its `C.size` gates
(`Fin C.size`): two gates `u` and `v` are adjacent iff one supplies an input wire to the other.

**Model note:** `gateGraph` is built on **gates only** (inputs excluded), whereas
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] and [Valiant1977] include input nodes.
Excluding inputs can only reduce undirected `SimpleGraph.treewidth` (and preserves Duffin-TTSP
subgraph membership), so for bounded-treewidth and Duffin-TTSP gate graphs the lower bounds
against `gateGraph`-based classes are at least as strong as bounds on the full input+gate
undirected graph. -/
@[expose] def gateGraph {σ : Signature} {n m : ℕ} (C : Circuit σ n m) :
    SimpleGraph (Fin C.size) where
  Adj u v :=
    (∃ a : Fin (σ.Arity (C.program.lines v).op), (C.program.lines v).wires a = .gate u) ∨
    (∃ a : Fin (σ.Arity (C.program.lines u).op), (C.program.lines u).wires a = .gate v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Nat.lt_irrefl u.val (C.program.lt_of_lines_wires_eq_gate u a u ha)
    · exact Nat.lt_irrefl u.val (C.program.lt_of_lines_wires_eq_gate u a u ha)⟩

/-- A circuit `C` has treewidth at most `tw` when its gate-dependency graph `gateGraph C` (gates
only, inputs excluded) has canonical `SimpleGraph.treewidth` at most `tw`. -/
@[expose] def HasTreewidthLe {σ : Signature} {n m : ℕ} (C : Circuit σ n m) (tw : ℕ) : Prop :=
  (gateGraph C).treewidth ≤ tw

/-- Syntax tree of a two-terminal series-parallel (TTSP) graph with designated source `0` and
sink `1`. -/
inductive SeriesParallelSpec : Type where
  /-- A single edge connecting source `0` to sink `1`. -/
  | edge : SeriesParallelSpec
  /-- Series composition identifying the sink of `left` with the source of `right`. -/
  | series (left right : SeriesParallelSpec) : SeriesParallelSpec
  /-- Parallel composition identifying both terminals of `left` and `right`. -/
  | parallel (left right : SeriesParallelSpec) : SeriesParallelSpec
  deriving DecidableEq, Repr

namespace SeriesParallelSpec

/-- Number of non-terminal (internal) vertices of a TTSP graph. Total vertex count is
`internalCount + 2`, with `0` the source and `1` the sink. -/
@[expose] def internalCount : SeriesParallelSpec → ℕ
  | .edge => 0
  | .series left right => left.internalCount + 1 + right.internalCount
  | .parallel left right => left.internalCount + right.internalCount

/-- Left embedding for series composition: `0 ↦ 0`, `1 ↦ 2 + left.internalCount`, internal
vertex `2 + i ↦ 2 + i`. -/
@[expose] def seriesLeftMap (left right : SeriesParallelSpec) :
    Fin (left.internalCount + 2) → Fin ((series left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨0, by simp [internalCount]⟩
  else if v.val = 1 then ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
  else ⟨v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Right embedding for series composition: `0 ↦ 2 + left.internalCount`, `1 ↦ 1`, internal
vertex `2 + j ↦ 3 + left.internalCount + j`. -/
@[expose] def seriesRightMap (left right : SeriesParallelSpec) :
    Fin (right.internalCount + 2) → Fin ((series left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
  else if v.val = 1 then ⟨1, by simp [internalCount]⟩
  else ⟨left.internalCount + 1 + v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Left embedding for parallel composition: `v ↦ v`. -/
@[expose] def parallelLeftMap (left right : SeriesParallelSpec) :
    Fin (left.internalCount + 2) → Fin ((parallel left right).internalCount + 2) := fun v =>
  ⟨v.val, by have := v.isLt; simp [internalCount]; omega⟩

/-- Right embedding for parallel composition: `0 ↦ 0`, `1 ↦ 1`, internal vertex
`2 + j ↦ 2 + left.internalCount + j`. -/
@[expose] def parallelRightMap (left right : SeriesParallelSpec) :
    Fin (right.internalCount + 2) → Fin ((parallel left right).internalCount + 2) := fun v =>
  if v.val = 0 then ⟨0, by simp [internalCount]⟩
  else if v.val = 1 then ⟨1, by simp [internalCount]⟩
  else ⟨left.internalCount + v.val, by have := v.isLt; simp [internalCount]; omega⟩

private theorem seriesLeftMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (seriesLeftMap left right) := by
  intro a b h
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val h
  simp only [seriesLeftMap] at hv
  split_ifs at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)

private theorem seriesRightMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (seriesRightMap left right) := by
  intro a b h
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val h
  simp only [seriesRightMap] at hv
  split_ifs at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)

private theorem parallelLeftMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (parallelLeftMap left right) := by
  intro a b h
  exact Fin.ext (by simpa [parallelLeftMap] using congrArg Fin.val h)

private theorem parallelRightMap_injective (left right : SeriesParallelSpec) :
    Function.Injective (parallelRightMap left right) := by
  intro a b h
  have ha := a.isLt; have hb := b.isLt
  have hv := congrArg Fin.val h
  simp only [parallelRightMap] at hv
  split_ifs at hv <;> simp only [] at hv <;> exact Fin.ext (by omega)

/-- Adjacency relation of a TTSP specification on `Fin (sp.internalCount + 2)`. -/
@[expose] def toAdj : (sp : SeriesParallelSpec) →
    Fin (sp.internalCount + 2) → Fin (sp.internalCount + 2) → Prop
  | .edge, u, v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
  | .series left right, u, v =>
      (∃ a b, left.toAdj a b ∧
        seriesLeftMap left right a = u ∧ seriesLeftMap left right b = v) ∨
      (∃ a b, right.toAdj a b ∧
        seriesRightMap left right a = u ∧ seriesRightMap left right b = v)
  | .parallel left right, u, v =>
      (∃ a b, left.toAdj a b ∧
        parallelLeftMap left right a = u ∧ parallelLeftMap left right b = v) ∨
      (∃ a b, right.toAdj a b ∧
        parallelRightMap left right a = u ∧ parallelRightMap left right b = v)

/-- Symmetry of `SeriesParallelSpec.toAdj`. -/
theorem toAdj_symm (sp : SeriesParallelSpec) {u v : Fin (sp.internalCount + 2)}
    (h : sp.toAdj u v) : sp.toAdj v u := by
  induction sp with
  | edge => exact h.symm.imp And.symm And.symm
  | series left right ihL ihR =>
    exact h.imp
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihL hab, hb, ha⟩)
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihR hab, hb, ha⟩)
  | parallel left right ihL ihR =>
    exact h.imp
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihL hab, hb, ha⟩)
      (fun ⟨a, b, hab, ha, hb⟩ => ⟨b, a, ihR hab, hb, ha⟩)

/-- Irreflexivity of `SeriesParallelSpec.toAdj`. -/
theorem toAdj_irrefl (sp : SeriesParallelSpec) (u : Fin (sp.internalCount + 2)) :
    ¬sp.toAdj u u := by
  induction sp with
  | edge =>
    intro h
    simp only [toAdj] at h
    omega
  | series left right ihL ihR =>
    rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact ihL a (seriesLeftMap_injective left right (ha.trans hb.symm) ▸ hab)
    · exact ihR a (seriesRightMap_injective left right (ha.trans hb.symm) ▸ hab)
  | parallel left right ihL ihR =>
    rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
    · exact ihL a (parallelLeftMap_injective left right (ha.trans hb.symm) ▸ hab)
    · exact ihR a (parallelRightMap_injective left right (ha.trans hb.symm) ▸ hab)

/-- Underlying undirected simple graph of a TTSP specification on `Fin (sp.internalCount + 2)`,
with `0` as source and `1` as sink. -/
@[expose] def toSimpleGraph (sp : SeriesParallelSpec) :
    SimpleGraph (Fin (sp.internalCount + 2)) where
  Adj := sp.toAdj
  symm := ⟨fun _ _ => sp.toAdj_symm⟩
  loopless := ⟨sp.toAdj_irrefl⟩

/-- Core `NiceTree` for a TTSP graph whose root bag is `{0, 1}` and whose maximum bag size is at
most `3` (width at most `2`). -/
private def toNiceTreeCore : (sp : SeriesParallelSpec) → NiceTree (Fin (sp.internalCount + 2))
  | .edge => .introduce ⟨0, by decide⟩ (.introduce ⟨1, by decide⟩ .leaf)
  | .series left right =>
    let mid : Fin ((series left right).internalCount + 2) :=
      ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
    let src : Fin ((series left right).internalCount + 2) := ⟨0, by simp [internalCount]⟩
    let snk : Fin ((series left right).internalCount + 2) := ⟨1, by simp [internalCount]⟩
    let tL := left.toNiceTreeCore.map (seriesLeftMap left right)
    let tR := right.toNiceTreeCore.map (seriesRightMap left right)
    .forget mid (.join (.introduce snk tL) (.introduce src tR))
  | .parallel left right =>
    let tL := left.toNiceTreeCore.map (parallelLeftMap left right)
    let tR := right.toNiceTreeCore.map (parallelRightMap left right)
    .join tL tR

private theorem toNiceTreeCore_spec (sp : SeriesParallelSpec) :
    sp.toNiceTreeCore.bag = ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (sp.internalCount + 2))) ∧
    sp.toNiceTreeCore.LocalValid ∧
    sp.toNiceTreeCore.maxBagCard ≤ 3 ∧
    (∀ v : Fin (sp.internalCount + 2), v ∈ sp.toNiceTreeCore.subtreeVerts) ∧
    (∀ u v : Fin (sp.internalCount + 2), sp.toSimpleGraph.Adj u v →
      sp.toNiceTreeCore.CoversFinset {u, v}) := by
  induction sp with
  | edge =>
    refine ⟨by ext v; simp [toNiceTreeCore, NiceTree.bag],
      by simp [toNiceTreeCore, NiceTree.LocalValid, NiceTree.subtreeVerts],
      by decide, fun v => ?_, fun u v huv => ?_⟩
    · simp only [toNiceTreeCore, NiceTree.subtreeVerts, Finset.mem_insert, Finset.notMem_empty,
        or_false]
      rcases v with ⟨_ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [internalCount] at hk
    · refine NiceTree.coversFinset_of_subset_bag fun w hw => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [toNiceTreeCore, NiceTree.bag, Finset.mem_insert, Finset.notMem_empty,
        or_false, Fin.ext_iff]
      simp only [toSimpleGraph, toAdj] at huv
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw with rfl | rfl <;> omega
  | series left right ihL ihR =>
    rcases ihL with ⟨hbagL, hvalL, hmaxL, hsubL, hcovL⟩
    rcases ihR with ⟨hbagR, hvalR, hmaxR, hsubR, hcovR⟩
    let mid : Fin ((series left right).internalCount + 2) :=
      ⟨2 + left.internalCount, by simp [internalCount]; omega⟩
    let src : Fin ((series left right).internalCount + 2) := ⟨0, by simp [internalCount]⟩
    let snk : Fin ((series left right).internalCount + 2) := ⟨1, by simp [internalCount]⟩
    let fL := seriesLeftMap left right
    let fR := seriesRightMap left right
    have hinjL := seriesLeftMap_injective left right
    have hinjR := seriesRightMap_injective left right
    have hfL0 : fL ⟨0, by omega⟩ = src := Fin.ext (by simp [fL, seriesLeftMap, src])
    have hfL1 : fL ⟨1, by omega⟩ = mid := Fin.ext (by simp [fL, seriesLeftMap, mid])
    have hfR0 : fR ⟨0, by omega⟩ = mid := Fin.ext (by simp [fR, seriesRightMap, mid])
    have hfR1 : fR ⟨1, by omega⟩ = snk := Fin.ext (by simp [fR, seriesRightMap, snk])
    let tL := left.toNiceTreeCore.map fL
    let tR := right.toNiceTreeCore.map fR
    have hbag_tL : tL.bag = {src, mid} := by
      dsimp only [tL]
      rw [NiceTree.bag_map hinjL, hbagL, Finset.image_insert, Finset.image_singleton]
      exact congrArg₂ insert hfL0 (congrArg singleton hfL1)
    have hbag_tR : tR.bag = {mid, snk} := by
      dsimp only [tR]
      rw [NiceTree.bag_map hinjR, hbagR, Finset.image_insert, Finset.image_singleton]
      exact congrArg₂ insert hfR0 (congrArg singleton hfR1)
    have hbag_tL' : (NiceTree.introduce snk tL).bag = {src, snk, mid} := by
      ext w
      simp only [NiceTree.bag, hbag_tL, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hbag_tR' : (NiceTree.introduce src tR).bag = {src, snk, mid} := by
      ext w
      simp only [NiceTree.bag, hbag_tR, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsnk_not : snk ∉ tL.subtreeVerts := by
      dsimp only [tL]
      rw [NiceTree.subtreeVerts_map, Finset.mem_image]
      rintro ⟨a, -, ha⟩
      have ha_lt := a.isLt
      have hv := congrArg Fin.val ha
      simp only [fL, seriesLeftMap, snk] at hv
      split_ifs at hv <;> simp only [] at hv <;> omega
    have hsrc_not : src ∉ tR.subtreeVerts := by
      dsimp only [tR]
      rw [NiceTree.subtreeVerts_map, Finset.mem_image]
      rintro ⟨a, -, ha⟩
      have ha_lt := a.isLt
      have hv := congrArg Fin.val ha
      simp only [fR, seriesRightMap, src] at hv
      split_ifs at hv <;> simp only [] at hv <;> omega
    have hdisj : Disjoint ((NiceTree.introduce snk tL).subtreeVerts \
        (NiceTree.introduce snk tL).bag) (NiceTree.introduce src tR).subtreeVerts := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      rw [Finset.mem_sdiff, hbag_tL'] at hwL
      dsimp only [tL, tR] at hwL hwR
      simp only [NiceTree.subtreeVerts, Finset.mem_insert, NiceTree.subtreeVerts_map,
        Finset.mem_image] at hwL hwR
      rcases hwL.1 with rfl | ⟨a, -, rfl⟩
      · exact hwL.2 (by simp)
      · rcases hwR with hEq | ⟨b, -, hEq⟩
        · exact hwL.2 (by simp [hEq])
        · have hv := congrArg Fin.val hEq
          have ha_lt := a.isLt
          have hb_lt := b.isLt
          have hnot0 : fL a ≠ src := fun h => hwL.2 (by simp [h])
          have hnotm : fL a ≠ mid := fun h => hwL.2 (by simp [h])
          have ha0 : a.val ≠ 0 := fun h => hnot0 (Fin.ext (by simp [fL, seriesLeftMap, src, h]))
          have ha1 : a.val ≠ 1 := fun h => hnotm (Fin.ext (by simp [fL, seriesLeftMap, mid, h]))
          have hfa : (fL a).val = a.val := by simp [fL, seriesLeftMap, ha0, ha1]
          rw [hfa] at hv
          simp only [fR, seriesRightMap] at hv
          split_ifs at hv <;> simp only [] at hv <;> omega
    have hcard3 : ({src, snk, mid} : Finset _).card ≤ 3 := Finset.card_le_three
    have hmax_tL : tL.maxBagCard ≤ 3 := by dsimp only [tL]; rwa [NiceTree.maxBagCard_map hinjL]
    have hmax_tR : tR.maxBagCard ≤ 3 := by dsimp only [tR]; rwa [NiceTree.maxBagCard_map hinjR]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext w
      have hmid_ne_src : mid ≠ src := by
        intro h; have := congrArg Fin.val h; simp only [mid, src] at this; omega
      have hmid_ne_snk : mid ≠ snk := by
        intro h; have := congrArg Fin.val h; simp only [mid, snk] at this; omega
      simp only [toNiceTreeCore, NiceTree.bag]
      change w ∈ (NiceTree.introduce snk tL).bag.erase mid ↔ w ∈ ({src, snk} : Finset _)
      rw [hbag_tL']
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨hmid_ne_src.symm, Or.inl rfl⟩
        · exact ⟨hmid_ne_snk.symm, Or.inr (Or.inl rfl)⟩
    · refine ⟨?_, hbag_tL'.trans hbag_tR'.symm, hdisj,
        ⟨hsnk_not, NiceTree.localValid_map hinjL hvalL⟩,
        ⟨hsrc_not, NiceTree.localValid_map hinjR hvalR⟩⟩
      change mid ∈ (NiceTree.introduce snk tL).bag
      rw [hbag_tL']
      simp
    · change max ((NiceTree.introduce snk tL).bag.erase mid).card
        (max (NiceTree.introduce snk tL).bag.card
          (max (max (insert snk tL.bag).card tL.maxBagCard)
            (max (insert src tR.bag).card tR.maxBagCard))) ≤ 3
      have he1 : ((NiceTree.introduce snk tL).bag.erase mid).card ≤ 3 :=
        Finset.card_erase_le.trans (hbag_tL' ▸ hcard3)
      have he2 : (NiceTree.introduce snk tL).bag.card ≤ 3 := hbag_tL' ▸ hcard3
      have he3 : (insert snk tL.bag).card ≤ 3 := by
        change (NiceTree.introduce snk tL).bag.card ≤ 3; exact he2
      have he4 : (insert src tR.bag).card ≤ 3 := by
        change (NiceTree.introduce src tR).bag.card ≤ 3; exact hbag_tR' ▸ hcard3
      omega
    · intro v
      simp only [toNiceTreeCore, NiceTree.subtreeVerts, Finset.mem_union, Finset.mem_insert,
        NiceTree.subtreeVerts_map, Finset.mem_image]
      by_cases h0 : v.val = 0
      · exact Or.inr (Or.inl (Fin.ext h0))
      · by_cases h1 : v.val = 1
        · exact Or.inl (Or.inl (Fin.ext h1))
        · by_cases hL : v.val < left.internalCount + 2
          · refine Or.inl (Or.inr ⟨⟨v.val, hL⟩, hsubL _, Fin.ext ?_⟩)
            simp [seriesLeftMap, h0, h1]
          · by_cases hm : v.val = left.internalCount + 2
            · refine Or.inl (Or.inr ⟨⟨1, by omega⟩, hsubL _, Fin.ext ?_⟩)
              simp [seriesLeftMap]; omega
            · have hr : v.val - (left.internalCount + 1) < right.internalCount + 2 := by
                have := v.isLt; simp [internalCount] at this; omega
              refine Or.inr (Or.inr ⟨⟨v.val - (left.internalCount + 1), hr⟩, hsubR _, Fin.ext ?_⟩)
              have hne0 : v.val - (left.internalCount + 1) ≠ 0 := by omega
              have hne1 : v.val - (left.internalCount + 1) ≠ 1 := by omega
              simp [seriesRightMap, hne0, hne1]; omega
    · intro u v huv
      simp only [toSimpleGraph, toAdj] at huv
      rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · have hc : tL.CoversFinset {fL a, fL b} := by
          simpa only [Finset.image_insert, Finset.image_singleton] using
            NiceTree.coversFinset_map hinjL (hcovL a b hab)
        exact Or.inr (Or.inr (Or.inl (Or.inr hc)))
      · have hc : tR.CoversFinset {fR a, fR b} := by
          simpa only [Finset.image_insert, Finset.image_singleton] using
            NiceTree.coversFinset_map hinjR (hcovR a b hab)
        exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
  | parallel left right ihL ihR =>
    rcases ihL with ⟨hbagL, hvalL, hmaxL, hsubL, hcovL⟩
    rcases ihR with ⟨hbagR, hvalR, hmaxR, hsubR, hcovR⟩
    let src : Fin ((parallel left right).internalCount + 2) := ⟨0, by simp [internalCount]⟩
    let snk : Fin ((parallel left right).internalCount + 2) := ⟨1, by simp [internalCount]⟩
    let fL := parallelLeftMap left right
    let fR := parallelRightMap left right
    have hinjL := parallelLeftMap_injective left right
    have hinjR := parallelRightMap_injective left right
    have hfL0 : fL ⟨0, by omega⟩ = src := Fin.ext rfl
    have hfL1 : fL ⟨1, by omega⟩ = snk := Fin.ext rfl
    have hfR0 : fR ⟨0, by omega⟩ = src := Fin.ext (by simp [fR, parallelRightMap, src])
    have hfR1 : fR ⟨1, by omega⟩ = snk := Fin.ext (by simp [fR, parallelRightMap, snk])
    let tL := left.toNiceTreeCore.map fL
    let tR := right.toNiceTreeCore.map fR
    have hbag_tL : tL.bag = {src, snk} := by
      dsimp only [tL]
      rw [NiceTree.bag_map hinjL, hbagL, Finset.image_insert, Finset.image_singleton]
      exact congrArg₂ insert hfL0 (congrArg singleton hfL1)
    have hbag_tR : tR.bag = {src, snk} := by
      dsimp only [tR]
      rw [NiceTree.bag_map hinjR, hbagR, Finset.image_insert, Finset.image_singleton]
      exact congrArg₂ insert hfR0 (congrArg singleton hfR1)
    have hdisj : Disjoint (tL.subtreeVerts \ tL.bag) tR.subtreeVerts := by
      rw [Finset.disjoint_left]
      intro w hwL hwR
      rw [Finset.mem_sdiff, hbag_tL] at hwL
      dsimp only [tL, tR] at hwL hwR
      simp only [NiceTree.subtreeVerts_map, Finset.mem_image] at hwL hwR
      rcases hwL.1 with ⟨a, -, rfl⟩
      rcases hwR with ⟨b, -, hEq⟩
      have hv := congrArg Fin.val hEq
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      have ha0 : a.val ≠ 0 := fun h => hwL.2 (by simp [fL, parallelLeftMap, src, Fin.ext_iff, h])
      have ha1 : a.val ≠ 1 := fun h => hwL.2 (by simp [fL, parallelLeftMap, snk, Fin.ext_iff, h])
      simp only [fL, parallelLeftMap, fR, parallelRightMap] at hv
      split_ifs at hv <;> simp only [] at hv <;> omega
    have hmax_tL : tL.maxBagCard ≤ 3 := by dsimp only [tL]; rwa [NiceTree.maxBagCard_map hinjL]
    have hmax_tR : tR.maxBagCard ≤ 3 := by dsimp only [tR]; rwa [NiceTree.maxBagCard_map hinjR]
    refine ⟨hbag_tL, ⟨hbag_tL.trans hbag_tR.symm, hdisj,
      NiceTree.localValid_map hinjL hvalL, NiceTree.localValid_map hinjR hvalR⟩, ?_, ?_, ?_⟩
    · change max tL.bag.card (max tL.maxBagCard tR.maxBagCard) ≤ 3
      have hcard2 : tL.bag.card ≤ 3 := (hbag_tL ▸ Finset.card_le_two).trans (by decide)
      omega
    · intro v
      simp only [toNiceTreeCore, NiceTree.subtreeVerts, Finset.mem_union,
        NiceTree.subtreeVerts_map, Finset.mem_image]
      by_cases hL : v.val < left.internalCount + 2
      · exact Or.inl ⟨⟨v.val, hL⟩, hsubL _, Fin.ext rfl⟩
      · have hr : v.val - left.internalCount < right.internalCount + 2 := by
          have := v.isLt; simp [internalCount] at this; omega
        refine Or.inr ⟨⟨v.val - left.internalCount, hr⟩, hsubR _, Fin.ext ?_⟩
        have hne0 : v.val - left.internalCount ≠ 0 := by omega
        have hne1 : v.val - left.internalCount ≠ 1 := by omega
        simp [parallelRightMap, hne0, hne1]; omega
    · intro u v huv
      simp only [toSimpleGraph, toAdj] at huv
      rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
      · have hc : tL.CoversFinset {fL a, fL b} := by
          simpa only [Finset.image_insert, Finset.image_singleton] using
            NiceTree.coversFinset_map hinjL (hcovL a b hab)
        exact Or.inr (Or.inl hc)
      · have hc : tR.CoversFinset {fR a, fR b} := by
          simpa only [Finset.image_insert, Finset.image_singleton] using
            NiceTree.coversFinset_map hinjR (hcovR a b hab)
        exact Or.inr (Or.inr hc)

/-- **Every two-terminal series-parallel graph has canonical `SimpleGraph.treewidth` at most
`2`.** -/
theorem treewidth_le_two (sp : SeriesParallelSpec) : sp.toSimpleGraph.treewidth ≤ 2 := by
  obtain ⟨hbag, hval, hmax, hsub, hcov⟩ := sp.toNiceTreeCore_spec
  let src : Fin (sp.internalCount + 2) := ⟨0, by omega⟩
  let snk : Fin (sp.internalCount + 2) := ⟨1, by omega⟩
  let T : NiceTree (Fin (sp.internalCount + 2)) := .forget src (.forget snk sp.toNiceTreeCore)
  have hsnk_mem : snk ∈ sp.toNiceTreeCore.bag := by rw [hbag]; simp [snk]
  have hsrc_mem : src ∈ (NiceTree.forget snk sp.toNiceTreeCore).bag := by
    simp [NiceTree.bag, hbag, src, snk]
  have hT_bag : T.bag = ∅ := by
    ext w
    simp only [T, NiceTree.bag, hbag, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2, rfl | rfl⟩
    · exact h1 rfl
    · exact h2 rfl
  let N : sp.toSimpleGraph.NiceTreeDecomposition :=
    { tree := T
      localValid := ⟨hsrc_mem, hsnk_mem, hval⟩
      bag_root := hT_bag
      exists_mem_bag := fun v => hsub v
      exists_adj_mem_bag := fun u v huv => Or.inr (Or.inr (hcov u v huv)) }
  have hN_width : N.width ≤ 2 := by
    rw [NiceTreeDecomposition.width_le_iff]
    change max T.bag.card
      (max (sp.toNiceTreeCore.bag.erase snk).card sp.toNiceTreeCore.maxBagCard) ≤ 3
    rw [hT_bag, Finset.card_empty]
    have h2 : (sp.toNiceTreeCore.bag.erase snk).card ≤ 3 :=
      (Finset.card_erase_le).trans ((hbag ▸ Finset.card_le_two).trans (by decide))
    omega
  rw [treewidth_le_iff_exists_rooted]
  exact ⟨_, N.toRootedTreeDecomposition, (N.toRootedTreeDecomposition_width).trans_le hN_width⟩

end SeriesParallelSpec

/-- A simple graph `G` is **Duffin two-terminal series-parallel (TTSP) embeddable** when it admits
an injective graph homomorphism into some two-terminal series-parallel graph (`SeriesParallelSpec`,
which has undirected `SimpleGraph.treewidth ≤ 2`).

**Model note:** This is the Duffin TTSP (`treewidth ≤ 2`) notion, **not** Valiant's series-parallel
(VSP) circuit class of [Valiant1977] and [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
Theorem 1 part (2). Valiant SP requires a *not-necessarily-injective* level labeling `ℓ : V → ℕ`
with `(u, v) ∈ E → ℓ(u) < ℓ(v)` and no crossing wires `ℓ(u) < ℓ(u') < ℓ(v) < ℓ(v')`, which does
not imply outerplanarity or `treewidth ≤ 2` (every synchronous layered circuit has
`ℓ(v) = ℓ(u) + 1` and is Valiant SP, including linear-size `< 2 n`-gate circuits with a
`K_{⌊√n⌋}` minor and `treewidth ≥ ⌊√n⌋ - 1 → ∞`). Hence `IsSeriesParallel` (and
`BoundedTreewidthLinearSize _ tw` for any fixed `tw`) does not contain linear-size Valiant SP
circuits. -/
@[expose] def IsSeriesParallel {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (sp : SeriesParallelSpec) (f : G →g sp.toSimpleGraph), Function.Injective f

/-- **Every Duffin-TTSP subgraph has canonical `SimpleGraph.treewidth` at most `2`.** -/
theorem IsSeriesParallel.treewidth_le_two {V : Type*} {G : SimpleGraph V}
    (h : IsSeriesParallel G) : G.treewidth ≤ 2 := by
  obtain ⟨sp, f, hf⟩ := h
  exact (treewidth_le_of_hom f hf).trans sp.treewidth_le_two

/-- Languages decidable by linear-size circuits over `(σ, I)`: there exists a constant `c` such
that every slice `L.slice n` is computed by a circuit of size at most `c * (n + 1)`. -/
@[expose] def LinearSize {σ : Signature} (I : Interpretation σ Bool) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1)}

/-- Languages decidable by linear-size `σ`-circuits whose gate-dependency graph `gateGraph C`
(gates only, inputs excluded) has canonical `SimpleGraph.treewidth` at most `tw`. -/
@[expose] def BoundedTreewidthLinearSize {σ : Signature} (I : Interpretation σ Bool)
    (tw : ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1) ∧ HasTreewidthLe C tw}

/-- Languages decidable by linear-size `σ`-circuits whose gate-dependency graph `gateGraph C`
(gates only, inputs excluded) is a Duffin two-terminal series-parallel subgraph
(`IsSeriesParallel`, i.e., embeds injectively into a `SeriesParallelSpec` graph, `treewidth ≤ 2`).
This class does not contain all linear-size Valiant series-parallel circuits of [Valiant1977]. -/
@[expose] def SeriesParallelLinearSize {σ : Signature} (I : Interpretation σ Bool) :
    Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1) ∧ IsSeriesParallel (gateGraph C)}

/-- `LinearSize Boolean.interpretation` is the union of canonical `Cslib.Circuits.Boolean.SIZE`
over linear bounds `fun n => c * (n + 1)`. -/
theorem mem_linearSize_deMorgan_iff {L : Language Bool} :
    L ∈ LinearSize Boolean.interpretation ↔
      ∃ c : ℕ, L ∈ Cslib.Circuits.Boolean.SIZE (fun n => c * (n + 1)) := by
  refine exists_congr fun c => forall_congr' fun n => ?_
  exact complexity_le_iff.symm

/-- **Series-parallel linear-size circuits embed into `BoundedTreewidthLinearSize I 2`.** -/
theorem seriesParallelLinearSize_subset_boundedTreewidthLinearSize {σ : Signature}
    (I : Interpretation σ Bool) :
    SeriesParallelLinearSize I ⊆ BoundedTreewidthLinearSize I 2 := by
  rintro L ⟨c, hL⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨C, hcomp, hsz, hsp⟩ := hL n
  exact ⟨C, hcomp, hsz, hsp.treewidth_le_two⟩

/-- Line-by-line embedding of a De Morgan circuit into `fullSignature 2 Bool` (`B₂`) preserving
gate count, evaluation, and exact `gateGraph`. -/
@[expose] def embedDeMorganLineToFull {n g : ℕ} :
    Line Boolean.signature n g → Line (fullSignature 2 Bool) n g
  | ⟨.const b, _⟩ => ⟨.con b, Fin.elim0⟩
  | ⟨.not, wires⟩ => ⟨.fn fun t => !t 0, fun _ => wires 0⟩
  | ⟨.and, wires⟩ => ⟨.fn fun t => t 0 && t 1, wires⟩
  | ⟨.or, wires⟩ => ⟨.fn fun t => t 0 || t 1, wires⟩

/-- `embedDeMorganLineToFull` preserves single-line evaluation under `fullInterpretation`. -/
theorem eval_embedDeMorganLineToFull {n g : ℕ} (line : Line Boolean.signature n g)
    (x : Fin n → Bool) (gates : Fin g → Bool) :
    (embedDeMorganLineToFull line).eval (fullInterpretation (k := 2)) x gates =
      line.eval Boolean.interpretation x gates := by
  rcases line with ⟨op, wires⟩
  cases op <;> rfl

private theorem mapWires_embedDeMorganLineToFull {n g g' : ℕ}
    (line : Line Boolean.signature n g) (f : Wire n g → Wire n g') :
    (embedDeMorganLineToFull line).mapWires f = embedDeMorganLineToFull (line.mapWires f) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    refine Line.ext rfl ?_
    funext a
    exact Fin.elim0 a
  | not => rfl
  | and => rfl
  | or => rfl

/-- Mapping a De Morgan program by `embedDeMorganLineToFull` commutes with `Program.lines`. -/
theorem lines_mapLines_embedDeMorgan {n g : ℕ} (p : Program Boolean.signature n g)
    (j : Fin g) :
    (p.mapLines embedDeMorganLineToFull).lines j = embedDeMorganLineToFull (p.lines j) := by
  induction p with
  | empty => exact Fin.elim0 j
  | gate p line ih =>
    refine Fin.lastCases ?_ ?_ j
    · simp only [Program.mapLines_gate, Program.lines_gate_last]
      exact mapWires_embedDeMorganLineToFull line _
    · intro k
      simp only [Program.mapLines_gate, Program.lines_gate_castSucc, ih k]
      exact mapWires_embedDeMorganLineToFull (p.lines k) _

private theorem gateGraph_mapLines_embedDeMorgan {n m : ℕ} (C : Circuit Boolean.signature n m) :
    gateGraph (C.mapLines embedDeMorganLineToFull) = gateGraph C := by
  have hpred : ∀ (v u : Fin C.size),
      (∃ a : Fin ((fullSignature 2 Bool).Arity
          ((C.program.mapLines embedDeMorganLineToFull).lines v).op),
        ((C.program.mapLines embedDeMorganLineToFull).lines v).wires a = .gate u) ↔
      (∃ a : Fin (Boolean.signature.Arity (C.program.lines v).op),
        (C.program.lines v).wires a = .gate u) := by
    intro v u
    rw [lines_mapLines_embedDeMorgan]
    rcases hline : C.program.lines v with ⟨op, wires⟩
    cases op with
    | const b =>
      simp only [embedDeMorganLineToFull]
      exact ⟨fun ⟨a, _⟩ => Fin.elim0 a, fun ⟨a, _⟩ => Fin.elim0 a⟩
    | not =>
      simp only [embedDeMorganLineToFull]
      exact ⟨fun ⟨_, ha⟩ => ⟨0, ha⟩, fun ⟨a, ha⟩ => ⟨⟨0, by decide⟩, Subsingleton.elim a 0 ▸ ha⟩⟩
    | and => rfl
    | or => rfl
  ext u v
  change ((∃ a, ((C.program.mapLines embedDeMorganLineToFull).lines v).wires a = .gate u) ∨
      (∃ a, ((C.program.mapLines embedDeMorganLineToFull).lines u).wires a = .gate v)) ↔ _
  rw [hpred v u, hpred u v]
  rfl

/-- Every De Morgan linear-size language is in `LinearSize (fullInterpretation (k := 2))`. -/
theorem linearSize_deMorgan_subset_fullBinary :
    LinearSize Boolean.interpretation ⊆ LinearSize (fullInterpretation (k := 2)) := by
  rintro L ⟨c, hL⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨C, hcomp, hsz⟩ := hL n
  let C' := C.mapLines embedDeMorganLineToFull
  refine ⟨C', fun x => ?_, hsz⟩
  rw [C.eval_mapLines eval_embedDeMorganLineToFull]
  exact hcomp x

/-- Every De Morgan bounded-treewidth linear-size language embeds into `fullSignature 2 Bool` with
identical treewidth and gate count. -/
theorem boundedTreewidthLinearSize_deMorgan_subset_fullBinary (tw : ℕ) :
    BoundedTreewidthLinearSize Boolean.interpretation tw ⊆
      BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw := by
  rintro L ⟨c, hL⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨C, hcomp, hsz, htw⟩ := hL n
  let C' := C.mapLines embedDeMorganLineToFull
  refine ⟨C', fun x => ?_, hsz, ?_⟩
  · rw [C.eval_mapLines eval_embedDeMorganLineToFull]
    exact hcomp x
  · rw [HasTreewidthLe, gateGraph_mapLines_embedDeMorgan]
    exact htw

end GateGraphAndSeriesParallel

/-! ### Part 2: Bounded-treewidth graph and circuit separator lemmas -/

section TreewidthSeparator

section TreewidthSeparatorRec

variable {V : Type*} [DecidableEq V]

/-- Every edge of `G` with an endpoint forgotten strictly below `T` is covered by some bag of
`T`. -/
private def EdgeLocal (G : SimpleGraph V) (T : NiceTree V) : Prop :=
  ∀ ⦃u w : V⦄, G.Adj u w → u ∈ T.subtreeVerts \ T.bag → T.CoversFinset {u, w}

private theorem edgeLocal_introduce {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hvalid : (NiceTree.introduce v child).LocalValid)
    (hloc : EdgeLocal G (.introduce v child)) : EdgeLocal G child := by
  intro u w huv hu
  have hu' : u ∈ (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag := by
    rw [Finset.mem_sdiff] at hu ⊢
    refine ⟨Finset.mem_insert_of_mem hu.1, fun hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hcb
    · exact hvalid.1 hu.1
    · exact hu.2 hcb
  rcases hloc huv hu' with hbag | hchild
  · have hu_in : u ∈ insert v child.bag := hbag (by simp)
    rw [Finset.mem_sdiff] at hu
    rcases Finset.mem_insert.mp hu_in with rfl | hcb
    · exact absurd hu.1 hvalid.1
    · exact absurd hcb hu.2
  · exact hchild

private theorem edgeLocal_forget {G : SimpleGraph V} {v : V} {child : NiceTree V}
    (hloc : EdgeLocal G (.forget v child)) : EdgeLocal G child := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag := by
    rw [Finset.mem_sdiff]
    exact ⟨hu.1, fun hm => hu.2 (Finset.erase_subset v _ hm)⟩
  rcases hloc huv hu' with hbag | hchild
  · exact absurd (Finset.erase_subset v _ (hbag (by simp))) hu.2
  · exact hchild

private theorem edgeLocal_join_left {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G left := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_union_left _ hu.1, hu.2⟩
  rcases hloc huv hu' with hbag | hL | hR
  · exact absurd (hbag (by simp)) hu.2
  · exact hL
  · have huR : u ∈ right.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hR (by simp)
    exact absurd huR (Finset.disjoint_left.mp hvalid.2.1 (Finset.mem_sdiff.mpr hu))

private theorem edgeLocal_join_right {G : SimpleGraph V} {left right : NiceTree V}
    (hvalid : (NiceTree.join left right).LocalValid)
    (hloc : EdgeLocal G (.join left right)) : EdgeLocal G right := by
  intro u w huv hu
  rw [Finset.mem_sdiff] at hu
  have hu' : u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_union_right _ hu.1, hvalid.1 ▸ hu.2⟩
  rcases hloc huv hu' with hbag | hL | hR
  · exact absurd (hvalid.1 ▸ hbag (by simp)) hu.2
  · have huL : u ∈ left.subtreeVerts := NiceTree.coversFinset_subset_subtreeVerts hL (by simp)
    have hdisjR := NiceTree.disjoint_join_right hvalid.1 hvalid.2.1
    exact absurd huL (Finset.disjoint_left.mp hdisjR (Finset.mem_sdiff.mpr hu))
  · exact hR

private theorem mem_subtreeVerts_of_edgeLocal {G : SimpleGraph V} {T : NiceTree V}
    (hloc : EdgeLocal G T) {u w : V} (huv : G.Adj u w) (hu : u ∈ T.subtreeVerts \ T.bag) :
    w ∈ T.subtreeVerts :=
  NiceTree.coversFinset_subset_subtreeVerts (hloc huv hu) (by simp)

/-- Inductive bottom-up greedy separator decomposition on a valid `NiceTree` for `L ≥ 1`. -/
private theorem niceTree_separator_rec (G : SimpleGraph V) (tw L : ℕ) (hL : 1 ≤ L)
    (T : NiceTree V) (hvalid : T.LocalValid) (hmax : T.maxBagCard ≤ tw + 1)
    (hloc : EdgeLocal G T) :
    ∃ (k : ℕ) (Cut Rem : Finset V) (Pieces : List (Finset V)),
      Cut ⊆ T.subtreeVerts ∧
      Cut.card ≤ k * (tw + 1) ∧
      k * (L + 1) + Rem.card ≤ (T.subtreeVerts \ T.bag).card ∧
      Rem ⊆ T.subtreeVerts \ T.bag ∧
      Disjoint Rem Cut ∧
      Rem.card ≤ L ∧
      (∀ P ∈ Pieces, P ⊆ T.subtreeVerts \ T.bag ∧ Disjoint P Cut ∧ P.card ≤ 2 * L ∧
        Disjoint Rem P ∧ ∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ P) ∧
      (∀ u ∈ T.subtreeVerts \ T.bag, u ∉ Cut → u ∈ Rem ∨ ∃ P ∈ Pieces, u ∈ P) := by
  induction T with
  | leaf =>
    refine ⟨0, ∅, ∅, [], Finset.Subset.rfl, by simp, by simp, Finset.Subset.rfl,
      Finset.disjoint_empty_left _, Nat.zero_le _, (fun _ h => nomatch h), fun u hu _ => ?_⟩
    simp [NiceTree.subtreeVerts] at hu
  | introduce v child ih =>
    have hmax_c : child.maxBagCard ≤ tw + 1 := by
      simp only [NiceTree.maxBagCard] at hmax; omega
    obtain ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, hchg, hRem_sub, hRem_disj, hRem_card,
      hPieces, hcov⟩ := ih hvalid.2 hmax_c (edgeLocal_introduce hvalid hloc)
    have hsdiff_eq : (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
        child.subtreeVerts \ child.bag := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hu, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact ⟨hu, fun h => hnot (Or.inr h)⟩
      · rintro ⟨hu, hnot⟩
        exact ⟨Or.inr hu, fun h => h.elim (fun heq => hvalid.1 (heq ▸ hu)) hnot⟩
    rw [hsdiff_eq]
    exact ⟨k, Cut, Rem, Pieces, hCut_sub.trans (Finset.subset_insert v _), hCut_card, hchg,
      hRem_sub, hRem_disj, hRem_card, hPieces, hcov⟩
  | forget v child ih =>
    have hmax_c : child.maxBagCard ≤ tw + 1 := by
      simp only [NiceTree.maxBagCard] at hmax; omega
    obtain ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, hchg, hRem_sub, hRem_disj, hRem_card,
      hPieces, hcov⟩ := ih hvalid.2 hmax_c (edgeLocal_forget hloc)
    have hsdiff_eq : (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
        insert v (child.subtreeVerts \ child.bag) := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_insert]
      constructor
      · rintro ⟨hu, hnot⟩
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨hu, fun h => hnot ⟨huv, h⟩⟩
      · rintro (rfl | ⟨hu, hnot⟩)
        · exact ⟨child.bag_subset_subtreeVerts hvalid.1, fun h => h.1 rfl⟩
        · exact ⟨hu, fun h => hnot h.2⟩
    have hv_not_sdiff : v ∉ child.subtreeVerts \ child.bag :=
      fun h => (Finset.mem_sdiff.mp h).2 hvalid.1
    have hcard_sdiff :
      ((NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag).card =
        (child.subtreeVerts \ child.bag).card + 1 := by
      rw [hsdiff_eq, Finset.card_insert_of_notMem hv_not_sdiff]
    by_cases hv_cut : v ∈ Cut
    · refine ⟨k, Cut, Rem, Pieces, hCut_sub, hCut_card, by omega,
        hRem_sub.trans (hsdiff_eq ▸ Finset.subset_insert v _), hRem_disj, hRem_card,
        fun P hP => ?_, fun u hu hu_cut => ?_⟩
      · obtain ⟨hPsub, hPdisj, hPcard, hPR, hPcl⟩ := hPieces P hP
        exact ⟨hPsub.trans (hsdiff_eq ▸ Finset.subset_insert v _), hPdisj, hPcard, hPR, hPcl⟩
      · rw [hsdiff_eq, Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact absurd hv_cut hu_cut
        · exact hcov u hu hu_cut
    · let R' := insert v Rem
      have hv_not_Rem : v ∉ Rem := fun h => hv_not_sdiff (hRem_sub h)
      have hR'_card : R'.card = Rem.card + 1 := Finset.card_insert_of_notMem hv_not_Rem
      have hR'_sub : R' ⊆ (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag :=
        by
        rw [hsdiff_eq]
        exact Finset.insert_subset_insert v hRem_sub
      have hR'_disj_Cut : Disjoint R' Cut :=
        Finset.disjoint_insert_left.mpr ⟨hv_cut, hRem_disj⟩
      have hR'_disj_P : ∀ P ∈ Pieces, Disjoint R' P := fun P hP => by
        obtain ⟨hPsub, -, -, hRP, -⟩ := hPieces P hP
        exact Finset.disjoint_insert_left.mpr ⟨fun hvP => hv_not_sdiff (hPsub hvP), hRP⟩
      by_cases hle : R'.card ≤ L
      · refine ⟨k, Cut, R', Pieces, hCut_sub, hCut_card, by omega, hR'_sub, hR'_disj_Cut, hle,
          fun P hP => ?_, fun u hu hu_cut => ?_⟩
        · obtain ⟨hPsub, hPdisj, hPcard, -, hPcl⟩ := hPieces P hP
          exact ⟨hPsub.trans (hsdiff_eq ▸ Finset.subset_insert v _), hPdisj, hPcard,
            hR'_disj_P P hP, hPcl⟩
        · rw [hsdiff_eq, Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact Or.inl (Finset.mem_insert_self _ Rem)
          · exact (hcov u hu hu_cut).imp (fun h => Finset.mem_insert_of_mem h) id
      · let B := (NiceTree.forget v child).bag
        have hB_card : B.card ≤ tw + 1 := (NiceTree.card_bag_le_maxBagCard _).trans hmax
        have hB_sub : B ⊆ (NiceTree.forget v child).subtreeVerts :=
          NiceTree.bag_subset_subtreeVerts _
        refine ⟨k + 1, Cut ∪ B, ∅, R' :: Pieces, Finset.union_subset hCut_sub hB_sub, ?_, ?_,
          Finset.empty_subset _, Finset.disjoint_empty_left _, Nat.zero_le _, ?_, ?_⟩
        · calc (Cut ∪ B).card ≤ Cut.card + B.card := Finset.card_union_le _ _
            _ ≤ k * (tw + 1) + (tw + 1) := Nat.add_le_add hCut_card hB_card
            _ = (k + 1) * (tw + 1) := by ring
        · rw [Finset.card_empty, add_zero, Nat.add_mul, one_mul, hcard_sdiff]
          omega
        · intro P hP
          rcases List.mem_cons.mp hP with rfl | hP
          · refine ⟨hR'_sub, Finset.disjoint_union_right.mpr
              ⟨hR'_disj_Cut,
                Finset.disjoint_left.mpr fun u hu hB => (Finset.mem_sdiff.mp (hR'_sub hu)).2 hB⟩,
              by omega, Finset.disjoint_empty_left _, ?_⟩
            intro u hu w huw hw_not
            have hw_sub : w ∈ (NiceTree.forget v child).subtreeVerts :=
              mem_subtreeVerts_of_edgeLocal hloc huw (hR'_sub hu)
            have hw_not_B : w ∉ B := fun h => hw_not (Finset.mem_union_right _ h)
            have hw_not_Cut : w ∉ Cut := fun h => hw_not (Finset.mem_union_left _ h)
            have hw_sdiff : w ∈ insert v (child.subtreeVerts \ child.bag) :=
              hsdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hw_sub, hw_not_B⟩
            rcases Finset.mem_insert.mp hw_sdiff with rfl | hw_c
            · exact Finset.mem_insert_self _ Rem
            · rcases hcov w hw_c hw_not_Cut with hw_rem | ⟨Q, hQ, hwQ⟩
              · exact Finset.mem_insert_of_mem hw_rem
              · have hu_not_Cut : u ∉ Cut := Finset.disjoint_left.mp hR'_disj_Cut hu
                have huQ : u ∈ Q := (hPieces Q hQ).2.2.2.2 w hwQ u huw.symm hu_not_Cut
                exact absurd huQ (Finset.disjoint_left.mp (hR'_disj_P Q hQ) hu)
          · obtain ⟨hPsub, hPdisj, hPcard, -, hPcl⟩ := hPieces P hP
            have hPsub' : P ⊆ (NiceTree.forget v child).subtreeVerts \ B :=
              hPsub.trans (hsdiff_eq ▸ Finset.subset_insert v _)
            refine ⟨hPsub', Finset.disjoint_union_right.mpr
              ⟨hPdisj,
                Finset.disjoint_left.mpr fun u hu hB => (Finset.mem_sdiff.mp (hPsub' hu)).2 hB⟩,
              hPcard, Finset.disjoint_empty_left _, fun u hu w huw hw_not =>
                hPcl u hu w huw fun h => hw_not (Finset.mem_union_left _ h)⟩
        · intro u hu hu_cut
          have hu_not_Cut : u ∉ Cut := fun h => hu_cut (Finset.mem_union_left _ h)
          rw [hsdiff_eq, Finset.mem_insert] at hu
          rcases hu with rfl | hu
          · exact Or.inr ⟨R', List.mem_cons_self, Finset.mem_insert_self _ Rem⟩
          · rcases hcov u hu hu_not_Cut with hu_rem | ⟨Q, hQ, huQ⟩
            · exact Or.inr ⟨R', List.mem_cons_self, Finset.mem_insert_of_mem hu_rem⟩
            · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩
  | join left right ihL ihR =>
    have hmaxL : left.maxBagCard ≤ tw + 1 := by
      simp only [NiceTree.maxBagCard] at hmax; omega
    have hmaxR : right.maxBagCard ≤ tw + 1 := by
      simp only [NiceTree.maxBagCard] at hmax; omega
    obtain ⟨kL, CutL, RemL, PiecesL, hCutL_sub, hCutL_card, hchgL, hRemL_sub, hRemL_disj,
      hRemL_card, hPiecesL, hcovL⟩ := ihL hvalid.2.2.1 hmaxL (edgeLocal_join_left hvalid hloc)
    obtain ⟨kR, CutR, RemR, PiecesR, hCutR_sub, hCutR_card, hchgR, hRemR_sub, hRemR_disj,
      hRemR_card, hPiecesR, hcovR⟩ := ihR hvalid.2.2.2 hmaxR (edgeLocal_join_right hvalid hloc)
    have hbag_eq : left.bag = right.bag := hvalid.1
    have hdisjLR : Disjoint (left.subtreeVerts \ left.bag) (right.subtreeVerts \ right.bag) :=
      hvalid.2.1.mono_right Finset.sdiff_subset
    have hsdiff_eq : (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag =
        (left.subtreeVerts \ left.bag) ∪ (right.subtreeVerts \ right.bag) := by
      ext u
      simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union]
      rw [hbag_eq]
      tauto
    have hcard_sdiff : ((NiceTree.join left right).subtreeVerts \
        (NiceTree.join left right).bag).card =
        (left.subtreeVerts \ left.bag).card + (right.subtreeVerts \ right.bag).card := by
      rw [hsdiff_eq, Finset.card_union_of_disjoint hdisjLR]
    have hdisjR_left : Disjoint (right.subtreeVerts \ right.bag) left.subtreeVerts :=
      NiceTree.disjoint_join_right hvalid.1 hvalid.2.1
    let CutLR := CutL ∪ CutR
    let R' := RemL ∪ RemR
    let PiecesLR := PiecesL ++ PiecesR
    have hCutLR_sub : CutLR ⊆ (NiceTree.join left right).subtreeVerts :=
      Finset.union_subset (hCutL_sub.trans Finset.subset_union_left)
        (hCutR_sub.trans Finset.subset_union_right)
    have hCutLR_card : CutLR.card ≤ (kL + kR) * (tw + 1) := by
      calc CutLR.card ≤ CutL.card + CutR.card := Finset.card_union_le _ _
        _ ≤ kL * (tw + 1) + kR * (tw + 1) := Nat.add_le_add hCutL_card hCutR_card
        _ = (kL + kR) * (tw + 1) := by ring
    have hR'_card : R'.card = RemL.card + RemR.card :=
      Finset.card_union_of_disjoint (hdisjLR.mono hRemL_sub hRemR_sub)
    have hR'_sub : R' ⊆ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag :=
      by
      rw [hsdiff_eq]
      exact Finset.union_subset_union hRemL_sub hRemR_sub
    have hRemL_disj_CutR : Disjoint RemL CutR :=
      (hvalid.2.1.mono_left hRemL_sub).mono_right hCutR_sub
    have hRemR_disj_CutL : Disjoint RemR CutL :=
      (hdisjR_left.mono_left hRemR_sub).mono_right hCutL_sub
    have hR'_disj_CutLR : Disjoint R' CutLR :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hRemL_disj, hRemL_disj_CutR⟩,
         Finset.disjoint_union_right.mpr ⟨hRemR_disj_CutL, hRemR_disj⟩⟩
    have hPiecesLR : ∀ P ∈ PiecesLR,
        P ⊆ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag ∧
        Disjoint P CutLR ∧ P.card ≤ 2 * L ∧ Disjoint R' P ∧
        ∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ CutLR → w ∈ P := by
      intro P hP
      rw [List.mem_append] at hP
      rcases hP with hPL | hPR
      · obtain ⟨hPsub, hPdisj, hPcard, hPRem, hPcl⟩ := hPiecesL P hPL
        refine ⟨hPsub.trans (hsdiff_eq ▸ Finset.subset_union_left),
          Finset.disjoint_union_right.mpr ⟨hPdisj,
            (hvalid.2.1.mono_left hPsub).mono_right hCutR_sub⟩,
          hPcard,
          Finset.disjoint_union_left.mpr ⟨hPRem,
            (hdisjLR.symm.mono_left hRemR_sub).mono_right hPsub⟩,
          fun u hu w huw hw_not => hPcl u hu w huw fun h => hw_not (Finset.mem_union_left _ h)⟩
      · obtain ⟨hPsub, hPdisj, hPcard, hPRem, hPcl⟩ := hPiecesR P hPR
        refine ⟨hPsub.trans (hsdiff_eq ▸ Finset.subset_union_right),
          Finset.disjoint_union_right.mpr ⟨(hdisjR_left.mono_left hPsub).mono_right hCutL_sub,
            hPdisj⟩,
          hPcard,
          Finset.disjoint_union_left.mpr ⟨(hdisjLR.mono_left hRemL_sub).mono_right hPsub, hPRem⟩,
          fun u hu w huw hw_not => hPcl u hu w huw fun h => hw_not (Finset.mem_union_right _ h)⟩
    have hcovLR : ∀ u ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag,
        u ∉ CutLR → u ∈ R' ∨ ∃ P ∈ PiecesLR, u ∈ P := by
      intro u hu hu_cut
      rw [hsdiff_eq, Finset.mem_union] at hu
      rcases hu with huL | huR
      · rcases hcovL u huL (fun h => hu_cut (Finset.mem_union_left _ h)) with hr | ⟨P, hP, huP⟩
        · exact Or.inl (Finset.mem_union_left _ hr)
        · exact Or.inr ⟨P, List.mem_append_left _ hP, huP⟩
      · rcases hcovR u huR (fun h => hu_cut (Finset.mem_union_right _ h)) with hr | ⟨P, hP, huP⟩
        · exact Or.inl (Finset.mem_union_right _ hr)
        · exact Or.inr ⟨P, List.mem_append_right _ hP, huP⟩
    by_cases hle : R'.card ≤ L
    · refine ⟨kL + kR, CutLR, R', PiecesLR, hCutLR_sub, hCutLR_card, ?_, hR'_sub,
        hR'_disj_CutLR, hle, hPiecesLR, hcovLR⟩
      rw [Nat.add_mul, hR'_card, hcard_sdiff]
      omega
    · let B := (NiceTree.join left right).bag
      have hB_card : B.card ≤ tw + 1 := (NiceTree.card_bag_le_maxBagCard _).trans hmax
      have hB_sub : B ⊆ (NiceTree.join left right).subtreeVerts :=
        NiceTree.bag_subset_subtreeVerts _
      refine ⟨kL + kR + 1, CutLR ∪ B, ∅, R' :: PiecesLR, Finset.union_subset hCutLR_sub hB_sub,
        ?_, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _, Nat.zero_le _, ?_, ?_⟩
      · calc (CutLR ∪ B).card ≤ CutLR.card + B.card := Finset.card_union_le _ _
          _ ≤ (kL + kR) * (tw + 1) + (tw + 1) := Nat.add_le_add hCutLR_card hB_card
          _ = (kL + kR + 1) * (tw + 1) := by ring
      · rw [Finset.card_empty, add_zero, Nat.add_mul, one_mul, Nat.add_mul, hcard_sdiff]
        omega
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP
        · refine ⟨hR'_sub, Finset.disjoint_union_right.mpr
            ⟨hR'_disj_CutLR,
              Finset.disjoint_left.mpr fun u hu hB => (Finset.mem_sdiff.mp (hR'_sub hu)).2 hB⟩,
            by omega, Finset.disjoint_empty_left _, ?_⟩
          intro u hu w huw hw_not
          have hw_sub : w ∈ (NiceTree.join left right).subtreeVerts :=
            mem_subtreeVerts_of_edgeLocal hloc huw (hR'_sub hu)
          have hw_not_B : w ∉ B := fun h => hw_not (Finset.mem_union_right _ h)
          have hw_not_CutLR : w ∉ CutLR := fun h => hw_not (Finset.mem_union_left _ h)
          have hw_sdiff : w ∈ (NiceTree.join left right).subtreeVerts \ B :=
            Finset.mem_sdiff.mpr ⟨hw_sub, hw_not_B⟩
          rcases hcovLR w hw_sdiff hw_not_CutLR with hw_r | ⟨Q, hQ, hwQ⟩
          · exact hw_r
          · have hu_not_CutLR : u ∉ CutLR := Finset.disjoint_left.mp hR'_disj_CutLR hu
            have huQ : u ∈ Q := (hPiecesLR Q hQ).2.2.2.2 w hwQ u huw.symm hu_not_CutLR
            exact absurd huQ (Finset.disjoint_left.mp (hPiecesLR Q hQ).2.2.2.1 hu)
        · obtain ⟨hPsub, hPdisj, hPcard, -, hPcl⟩ := hPiecesLR P hP
          refine ⟨hPsub, Finset.disjoint_union_right.mpr
            ⟨hPdisj,
              Finset.disjoint_left.mpr fun u hu hB => (Finset.mem_sdiff.mp (hPsub hu)).2 hB⟩,
            hPcard, Finset.disjoint_empty_left _, fun u hu w huw hw_not =>
              hPcl u hu w huw fun h => hw_not (Finset.mem_union_left _ h)⟩
      · intro u hu hu_cut
        rcases hcovLR u hu (fun h => hu_cut (Finset.mem_union_left _ h)) with hu_r | ⟨Q, hQ, huQ⟩
        · exact Or.inr ⟨R', List.mem_cons_self, hu_r⟩
        · exact Or.inr ⟨Q, List.mem_cons_of_mem _ hQ, huQ⟩

end TreewidthSeparatorRec

open Classical in
/-- **Standard bounded-treewidth graph separator lemma** (proved directly from
`NiceTreeDecomposition`, not attributed to [Valiant1977], since `SimpleGraph.treewidth` postdates
Valiant 1977): every finite graph `G` of canonical `SimpleGraph.treewidth` at most `tw` and
threshold `L` admits a vertex cut `Cut` of size at most `(Fintype.card V / (L + 1)) * (tw + 1)`
such that every connected component of `G` with `Cut` deleted has cardinality at most `2 * L`.

Used below for the bounded-treewidth and Duffin-TTSP `¬NSETH` lower bounds (an undirected
treewidth analogue of [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2));
unlike Valiant's directed path-depth separator [Valiant1977], this undirected separator does not
cover general Valiant series-parallel (VSP) circuits, which can have unbounded treewidth. -/
theorem exists_treewidth_separator_cut {V : Type*} [Fintype V] (G : SimpleGraph V) {tw : ℕ}
    (htw : G.treewidth ≤ tw) (L : ℕ) :
    ∃ Cut : Finset V,
      Cut.card ≤ (Fintype.card V / (L + 1)) * (tw + 1) ∧
      ∀ v : V, v ∉ Cut →
        (Finset.univ.filter fun u : V =>
          ∃ p : G.Walk v u, ∀ w ∈ p.support, w ∉ Cut).card ≤ 2 * L := by
  classical
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨Finset.univ, ?_, fun v hv => absurd (Finset.mem_univ v) hv⟩
    simp only [Finset.card_univ, zero_add, Nat.div_one]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos tw)
  · obtain ⟨_, D, hD⟩ := treewidth_le_iff.mp htw
    obtain ⟨N, hN_width, -⟩ := D.exists_niceTreeDecomposition
    have hmax : N.tree.maxBagCard ≤ tw + 1 :=
      (NiceTreeDecomposition.width_le_iff N).mp (hN_width.trans hD)
    have hloc : EdgeLocal G N.tree := fun u w huv _ => N.exists_adj_mem_bag huv
    obtain ⟨k, Cut, Rem, Pieces, -, hCut_card, hchg, -, hRem_disj, hRem_card, hPieces, hcov⟩ :=
      niceTree_separator_rec G tw L hL N.tree N.localValid hmax hloc
    have huniv : N.tree.subtreeVerts \ N.tree.bag = Finset.univ := by
      ext v
      simp [N.bag_root, N.exists_mem_bag v]
    rw [huniv, Finset.card_univ] at hchg
    have hk_le : k ≤ Fintype.card V / (L + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < L + 1)).mpr (by omega)
    refine ⟨Cut, hCut_card.trans (Nat.mul_le_mul_right (tw + 1) hk_le), fun v hv => ?_⟩
    have hRem_closed : ∀ u ∈ Rem, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ Rem := by
      intro u hu w huw hw_cut
      rcases hcov w (huniv ▸ Finset.mem_univ w) hw_cut with hw_rem | ⟨Q, hQ, hwQ⟩
      · exact hw_rem
      · have hu_not_Cut : u ∉ Cut := Finset.disjoint_left.mp hRem_disj hu
        have huQ : u ∈ Q := (hPieces Q hQ).2.2.2.2 w hwQ u huw.symm hu_not_Cut
        exact absurd huQ (Finset.disjoint_left.mp (hPieces Q hQ).2.2.2.1 hu)
    have hwalk_closed : ∀ (P : Finset V), (∀ u ∈ P, ∀ w : V, G.Adj u w → w ∉ Cut → w ∈ P) →
        ∀ {a b : V} (p : G.Walk a b), a ∈ P → (∀ w ∈ p.support, w ∉ Cut) → b ∈ P := by
      intro P hcl a b p ha hp
      induction p with
      | nil => exact ha
      | @cons x y z hxy p ih =>
        have hy_not : y ∉ Cut := hp y (by simp)
        have hyP : y ∈ P := hcl x ha y hxy hy_not
        exact ih hyP fun w hw => hp w (by simp [hw])
    rcases hcov v (huniv ▸ Finset.mem_univ v) hv with hvR | ⟨P, hP, hvP⟩
    · refine (Finset.card_le_card (t := Rem) fun u hu => ?_).trans (hRem_card.trans (by omega))
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
      exact hwalk_closed Rem hRem_closed p hvR hp
    · obtain ⟨-, -, hPcard, -, hPcl⟩ := hPieces P hP
      refine (Finset.card_le_card (t := P) fun u hu => ?_).trans hPcard
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
      exact hwalk_closed P hPcl p hvP hp

/-! ### Circuit-level backward cones and cut-bounded boundary wire dependencies -/

section CircuitSeparator

variable {σ : Signature} {n : ℕ}

/-- Topological rank on `Wire n g`: inputs have rank `0` and gate `j` has rank `j.val + 1`. -/
private def wireRank {g : ℕ} : Wire n g → ℕ
  | .input _ => 0
  | .gate j => j.val + 1

private theorem wireRank_lines_lt {g : ℕ} (p : Program σ n g) (j : Fin g)
    (a : Fin (σ.Arity (p.lines j).op)) :
    wireRank ((p.lines j).wires a) < wireRank (n := n) (.gate j) := by
  cases hw : (p.lines j).wires a with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (p.lt_of_lines_wires_eq_gate j a j' hw)

/-- Backward gate cone of a wire `w` in `C` avoiding cut gates `Cut`: all non-cut gates reachable
backwards from `w` without passing through `Cut`. -/
@[expose] def backwardCone (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) :
    Wire n C.size → Finset (Fin C.size)
  | .input _ => ∅
  | .gate j =>
    if j ∈ Cut then ∅
    else insert j (Finset.univ.biUnion fun a => backwardCone C Cut ((C.program.lines j).wires a))
termination_by w => match w with | .input _ => 0 | .gate j => j.val + 1
decreasing_by
  cases hw : (C.program.lines j).wires a with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (C.program.lt_of_lines_wires_eq_gate j a j' hw)

/-- Boundary wires (input wires `.inl i` and cut gates `.inr c`) supplying the value of wire `w`
in `C` when evaluation stops at cut gates `Cut`. -/
@[expose] def residualWireDep (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) :
    Wire n C.size → Finset (Fin n ⊕ Fin C.size)
  | .input i => {.inl i}
  | .gate j =>
    if j ∈ Cut then {.inr j}
    else Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a)
termination_by w => match w with | .input _ => 0 | .gate j => j.val + 1
decreasing_by
  cases hw : (C.program.lines j).wires a with
  | input _ => exact Nat.succ_pos _
  | gate j' => exact Nat.succ_lt_succ (C.program.lt_of_lines_wires_eq_gate j a j' hw)

/-- Boundary wires (inputs and cut gates) supplying the immediate input wires of gate `j` in `C`
without short-circuiting at `j` itself. -/
@[expose] def gateCheckWireDep (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    (j : Fin C.size) : Finset (Fin n ⊕ Fin C.size) :=
  Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a)

/-- Unfolding equation for `backwardCone` on an input wire. -/
theorem backwardCone_input (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) (i : Fin n) :
    backwardCone C Cut (.input i) = ∅ := by
  rw [backwardCone]

/-- Unfolding equation for `backwardCone` on a non-cut gate wire. -/
theorem backwardCone_gate_of_notMem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∉ Cut) :
    backwardCone C Cut (.gate j) =
      insert j (Finset.univ.biUnion fun a => backwardCone C Cut ((C.program.lines j).wires a)) := by
  rw [backwardCone]
  exact ite_eq_right hj

/-- Unfolding equation for `backwardCone` on a cut gate wire. -/
theorem backwardCone_gate_of_mem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∈ Cut) : backwardCone C Cut (.gate j) = ∅ := by
  rw [backwardCone]
  exact ite_eq_left hj

/-- Unfolding equation for `residualWireDep` on an input wire. -/
theorem residualWireDep_input (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) (i : Fin n) :
    residualWireDep C Cut (.input i) = {.inl i} := by
  rw [residualWireDep]

/-- Unfolding equation for `residualWireDep` on a non-cut gate wire. -/
theorem residualWireDep_gate_of_notMem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∉ Cut) :
    residualWireDep C Cut (.gate j) =
      Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a) := by
  rw [residualWireDep]
  exact ite_eq_right hj

/-- Unfolding equation for `residualWireDep` on a cut gate wire. -/
theorem residualWireDep_gate_of_mem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∈ Cut) : residualWireDep C Cut (.gate j) = {.inr j} := by
  rw [residualWireDep]
  exact ite_eq_left hj

/-- Every gate in `backwardCone C Cut (.gate v)` is reachable from `v` in `gateGraph C` via a walk
avoiding `Cut`. -/
private theorem mem_backwardCone_imp_walk (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    (v : Fin C.size) (hv : v ∉ Cut) :
    ∀ u ∈ backwardCone C Cut (.gate v),
      ∃ p : (gateGraph C).Walk v u, ∀ w ∈ p.support, w ∉ Cut := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro u hu
    rw [backwardCone_gate_of_notMem C Cut hv, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · refine ⟨.nil, fun w hw => ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      rwa [hw]
    · rw [Finset.mem_biUnion] at hu
      obtain ⟨a, -, hu_a⟩ := hu
      cases hwa : (C.program.lines v).wires a with
      | input i =>
        rw [hwa, backwardCone_input] at hu_a
        exact (Finset.notMem_empty u hu_a).elim
      | gate j' =>
        rw [hwa] at hu_a
        by_cases hj' : j' ∈ Cut
        · rw [backwardCone_gate_of_mem C Cut hj'] at hu_a
          exact (Finset.notMem_empty u hu_a).elim
        · have hlt : j' < v := C.program.lt_of_lines_wires_eq_gate v a j' hwa
          obtain ⟨p, hp⟩ := ih j' hlt hj' u hu_a
          have hadj : (gateGraph C).Adj v j' := Or.inr ⟨a, hwa⟩
          refine ⟨.cons hadj p, fun w hw => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hv
          · exact hp w hw

/-- Every boundary wire in `residualWireDep C Cut (.gate j)` (for `j ∉ Cut`) is an incoming wire
of some gate in `backwardCone C Cut (.gate j)`. -/
private theorem residualWireDep_subset_cone_inputs (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∉ Cut) :
    residualWireDep C Cut (.gate j) ⊆
      (backwardCone C Cut (.gate j)).biUnion fun u =>
        Finset.univ.image fun a : Fin (σ.Arity (C.program.lines u).op) =>
          match (C.program.lines u).wires a with
          | .input i => Sum.inl i
          | .gate g => Sum.inr g := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [residualWireDep_gate_of_notMem C Cut hj]
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨a, -, hxa⟩ := hx
    cases hwa : (C.program.lines j).wires a with
    | input i =>
      rw [hwa, residualWireDep_input, Finset.mem_singleton] at hxa
      subst hxa
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hwa]⟩⟩
      rw [backwardCone_gate_of_notMem C Cut hj]
      exact Finset.mem_insert_self j _
    | gate j' =>
      rw [hwa] at hxa
      by_cases hj' : j' ∈ Cut
      · rw [residualWireDep_gate_of_mem C Cut hj', Finset.mem_singleton] at hxa
        subst hxa
        rw [Finset.mem_biUnion]
        refine ⟨j, ?_, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [hwa]⟩⟩
        rw [backwardCone_gate_of_notMem C Cut hj]
        exact Finset.mem_insert_self j _
      · have hlt : j' < j := C.program.lt_of_lines_wires_eq_gate j a j' hwa
        have hsub := ih j' hlt hj' hxa
        rw [Finset.mem_biUnion] at hsub ⊢
        obtain ⟨u, hu_cone, hu_img⟩ := hsub
        refine ⟨u, ?_, hu_img⟩
        rw [backwardCone_gate_of_notMem C Cut hj]
        exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, by rwa [hwa]⟩)

private theorem card_residualWireDep_gate_le (C : Circuit σ n 1) (hfan : C.FanInAtMost 2)
    (Cut : Finset (Fin C.size)) {j : Fin C.size} (hj : j ∉ Cut) :
    (residualWireDep C Cut (.gate j)).card ≤ 2 * (backwardCone C Cut (.gate j)).card := by
  let S := backwardCone C Cut (.gate j)
  let inWires (u : Fin C.size) : Finset (Fin n ⊕ Fin C.size) :=
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines u).op) =>
      match (C.program.lines u).wires a with
      | .input i => Sum.inl i
      | .gate g => Sum.inr g
  have h1 : (residualWireDep C Cut (.gate j)).card ≤ (S.biUnion inWires).card :=
    Finset.card_le_card (residualWireDep_subset_cone_inputs C Cut hj)
  have h2 : (S.biUnion inWires).card ≤ ∑ u ∈ S, (inWires u).card := Finset.card_biUnion_le
  have h3 : ∑ u ∈ S, (inWires u).card ≤ ∑ _u ∈ S, 2 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have har : σ.Arity (C.program.lines u).op ≤ 2 := Program.fanInAtMost_iff.mp hfan u
    exact Finset.card_image_le.trans (by simpa only [Finset.card_univ, Fintype.card_fin] using har)
  have h4 : ∑ _u ∈ S, 2 = 2 * S.card := by simp [mul_comm]
  exact h1.trans (h2.trans (h3.trans_eq h4))

/-- **Standard bounded-treewidth circuit separator lemma** (proved directly from
`exists_treewidth_separator_cut` via `NiceTreeDecomposition`, not attributed to [Valiant1977],
since `SimpleGraph.treewidth` postdates Valiant 1977): every fan-in-`≤ 2` circuit `C` of canonical
gate-graph treewidth at most `tw` and threshold `L` admits a gate cut `Cut` of size at most
`(C.size / (L + 1)) * (tw + 1)` such that:
1. every non-cut gate `v` has backward cone of size at most `2 * L`,
2. every wire `w` has at most `4 * L + 1` cut-bounded boundary dependencies,
3. every gate `j` has at most `8 * L + 2` cut-bounded check dependencies.

Used below for the bounded-treewidth and Duffin-TTSP `¬NSETH` lower bounds (an undirected
treewidth analogue of [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2));
unlike Valiant's directed path-depth separator [Valiant1977], this undirected separator does not
cover general Valiant series-parallel (VSP) circuits, which can have unbounded treewidth. -/
theorem exists_circuit_treewidth_separator (C : Circuit σ n 1) (hfan : C.FanInAtMost 2)
    {tw : ℕ} (htw : HasTreewidthLe C tw) (L : ℕ) :
    ∃ Cut : Finset (Fin C.size),
      Cut.card ≤ (C.size / (L + 1)) * (tw + 1) ∧
      (∀ v : Fin C.size, v ∉ Cut → (backwardCone C Cut (.gate v)).card ≤ 2 * L) ∧
      (∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ 4 * L + 1) ∧
      (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 8 * L + 2) := by
  classical
  obtain ⟨Cut, hCut_card, hcomp⟩ := exists_treewidth_separator_cut (gateGraph C) htw L
  have hCut_sz : Cut.card ≤ (C.size / (L + 1)) * (tw + 1) := by
    simpa only [Fintype.card_fin] using hCut_card
  have hcone : ∀ v : Fin C.size, v ∉ Cut → (backwardCone C Cut (.gate v)).card ≤ 2 * L := by
    intro v hv
    refine (Finset.card_le_card (t := Finset.univ.filter fun u =>
        ∃ p : (gateGraph C).Walk v u, ∀ w ∈ p.support, w ∉ Cut) fun u hu => ?_).trans (hcomp v hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, mem_backwardCone_imp_walk C Cut v hv u hu⟩
  have hres : ∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ 4 * L + 1 := by
    intro w
    cases w with
    | input i =>
      rw [residualWireDep_input, Finset.card_singleton]
      omega
    | gate j =>
      by_cases hj : j ∈ Cut
      · rw [residualWireDep_gate_of_mem C Cut hj, Finset.card_singleton]
        omega
      · have h1 := card_residualWireDep_gate_le C hfan Cut hj
        have h2 := hcone j hj
        omega
  have hchk : ∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 8 * L + 2 := by
    intro j
    calc (gateCheckWireDep C Cut j).card
        ≤ ∑ a : Fin (σ.Arity (C.program.lines j).op),
            (residualWireDep C Cut ((C.program.lines j).wires a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a : Fin (σ.Arity (C.program.lines j).op), (4 * L + 1) :=
          Finset.sum_le_sum fun a _ => hres _
      _ = σ.Arity (C.program.lines j).op * (4 * L + 1) := by simp
      _ ≤ 2 * (4 * L + 1) := Nat.mul_le_mul_right _ (Program.fanInAtMost_iff.mp hfan j)
      _ = 8 * L + 2 := by ring
  exact ⟨Cut, hCut_sz, hcone, hres, hchk⟩

end CircuitSeparator

end TreewidthSeparator

/-! ### Part 3: Full-binary prefix hardwiring and canonical `E^NP` witness language -/

section HardwireAndWitness

open Turing.MultiTapeTM

private instance instFiniteFullOp2Bool : Finite (FullOp 2 Bool) :=
  Finite.of_equiv (Bool ⊕ ((Fin 2 → Bool) → Bool))
    { toFun := Sum.elim .con .fn
      invFun := fun
        | .con b => .inl b
        | .fn f => .inr f
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun op => by cases op <;> rfl }

/-- Canonical 5-bit injective encoding of `FullOp 2 Bool`. -/
private def encFullOp2 : (fullSignature 2 Bool).Op ↪ List Bool where
  toFun
    | .con b => [false, b]
    | .fn f =>
      [true, f (fun _ => false), f (fun i => i == 1), f (fun i => i == 0), f (fun _ => true)]
  inj' := by
    intro op₁ op₂ h
    cases op₁ with
    | con b₁ =>
      cases op₂ with
      | con b₂ =>
        simp only [List.cons.injEq, and_true, true_and] at h
        exact congrArg FullOp.con h
      | fn _ => cases h
    | fn f₁ =>
      cases op₂ with
      | con _ => cases h
      | fn f₂ =>
        simp only [List.cons.injEq, true_and, and_true] at h
        obtain ⟨h00, h01, h10, h11⟩ := h
        congr 1
        funext u
        have hu : u = (match u 0, u 1 with
            | false, false => fun _ => false
            | false, true => fun i => i == 1
            | true, false => fun i => i == 0
            | true, true => fun _ => true) := by
          funext ⟨v, hv⟩
          match v, hv with
          | 0, _ => change u 0 = _; cases u 0 <;> cases u 1 <;> rfl
          | 1, _ => change u 1 = _; cases u 0 <;> cases u 1 <;> rfl
          | v + 2, hv => exact absurd hv (by omega)
        rw [hu]
        cases u 0 <;> cases u 1
        · exact h00
        · exact h01
        · exact h10
        · exact h11

private theorem length_encFullOp2_le (op : (fullSignature 2 Bool).Op) :
    (encFullOp2 op).length ≤ 5 := by
  cases op with
  | con _ => exact (show 2 ≤ 5 by decide)
  | fn _ => exact le_rfl

private noncomputable def partialDecoderFullOp2 : PartialDecoder encFullOp2 := by
  classical
  let _ : Finite (fullSignature 2 Bool).Op := instFiniteFullOp2Bool
  let _ := Fintype.ofFinite (fullSignature 2 Bool).Op
  let elems : List (fullSignature 2 Bool).Op := Finset.univ.toList
  let cand : List Bool → Option (fullSignature 2 Bool).Op := fun w =>
    elems.foldr (fun a rest => if encFullOp2 a = w then some a else rest) none
  have hcand (v : (fullSignature 2 Bool).Op) : cand (encFullOp2 v) = some v := by
    have hmem : v ∈ elems := Finset.mem_toList.mpr (Finset.mem_univ v)
    suffices ∀ l : List (fullSignature 2 Bool).Op, v ∈ l →
        l.foldr (fun a rest => if encFullOp2 a = encFullOp2 v then some a else rest) none = some v
      from this elems hmem
    intro l hl
    induction l with
    | nil => nomatch hl
    | cons a l ih =>
      simp only [List.foldr_cons]
      by_cases hav : a = v
      · subst hav; simp only [↓reduceIte]
      · have hne : encFullOp2 a ≠ encFullOp2 v := fun h => hav (encFullOp2.injective h)
        simp only [hne, ↓reduceIte]
        exact ih (List.mem_of_ne_of_mem (Ne.symm hav) hl)
  have hcomp : ComputableInPolyTime cand encBits (encOption encFullOp2) := by
    suffices ∀ l : List (fullSignature 2 Bool).Op, ComputableInPolyTime
        (fun w => l.foldr (fun a rest => if encFullOp2 a = w then some a else rest) none)
        encBits (encOption encFullOp2) from this elems
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const none
    | cons a l ih =>
      simpa only [List.foldr_cons, decide_eq_true_eq] using
        ((ComputableInPolyTime.const (encFullOp2 a)).decide_eq' ComputableInPolyTime.id').ite
          (ComputableInPolyTime.const (some a)) ih
  exact PartialDecoder.checked cand hcand hcomp

private theorem length_encCode_fullOp2_le {r s : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (hs : W.size ≤ s) :
    (Circuit.encCode encFullOp2 W.code).length ≤
      (s + 1) * (40 + 22 * (Nat.size (r + s) + 1)) := by
  have hwf : Program.IsCodeFrom (fullSignature 2 Bool) r 0 W.code.1 ∧ W.code.2.length = 1 ∧
      ∀ i ∈ W.code.2, i < r + W.code.1.length :=
    Circuit.isSome_ofCode_iff.mp (by simp only [Circuit.ofCode_code, Option.isSome_some])
  rcases hwf with ⟨hisCode, hout_len, hout_lt⟩
  have hlen_fst : W.code.1.length = W.size := Circuit.length_code_fst W
  set L_w := Nat.size (r + s)
  have hwire_len {w : ℕ} (hw : w < r + W.size) : (encNat w).length ≤ L_w := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size (by omega)
  have hgate_len (j : ℕ) (hj : j < W.code.1.length) :
      (delimit (Circuit.encGate encFullOp2 W.code.1[j])).length ≤
        2 * (11 + 2 * (2 * L_w + 1)) + 1 := by
    obtain ⟨har, hwires⟩ := hisCode.getElem j hj
    have hop_j : (encFullOp2 W.code.1[j].1).length ≤ 5 := length_encFullOp2_le _
    have har_le : W.code.1[j].2.length ≤ 2 := by
      rw [har]
      cases W.code.1[j].1 <;> simp [fullSignature]
    have hw_list : (encList encNat W.code.1[j].2).length ≤ 2 * (2 * L_w + 1) := by
      rw [length_encList]
      calc (W.code.1[j].2.map fun w => 2 * (encNat w).length + 1).sum
          ≤ (W.code.1[j].2.map fun _ => 2 * L_w + 1).sum := by
            refine List.sum_le_sum fun w hw => ?_
            have := hwire_len ((hwires w hw).trans_le (by omega))
            omega
        _ = W.code.1[j].2.length * (2 * L_w + 1) := by
            simp only [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ 2 * (2 * L_w + 1) := Nat.mul_le_mul_right _ har_le
    rw [length_delimit, Circuit.encGate, length_encProd]
    omega
  have hgates_sum : (encList (Circuit.encGate encFullOp2) W.code.1).length ≤
      s * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := by
    rw [length_encList]
    calc (W.code.1.map fun g => 2 * (Circuit.encGate encFullOp2 g).length + 1).sum
        ≤ (W.code.1.map fun _ => 2 * (11 + 2 * (2 * L_w + 1)) + 1).sum := by
          refine List.sum_le_sum fun g hg => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          simpa only [length_delimit] using hgate_len j hj
      _ = W.code.1.length * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := by
          simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ ≤ s * (2 * (11 + 2 * (2 * L_w + 1)) + 1) := Nat.mul_le_mul_right _ (hlen_fst ▸ hs)
  have hout_sum : (encList encNat W.code.2).length ≤ 2 * L_w + 1 := by
    obtain ⟨o, ho⟩ := List.length_eq_one_iff.mp hout_len
    rw [ho, encList_cons, encList_nil, List.append_nil, length_delimit]
    have ho_lt : o < r + W.size :=
      hlen_fst ▸ hout_lt o (by rw [ho]; exact List.mem_singleton_self o)
    have := hwire_len ho_lt
    omega
  rw [Circuit.encCode, length_encProd]
  nlinarith

/-! #### Direct prefix hardwiring in `fullSignature 2 Bool` preserving treewidth up to `+2` -/

/-- Two-gate constant base program (`gate 0 = false`, `gate 1 = true`) on `r` inputs. -/
private def constBaseProgram (r : ℕ) : Program (fullSignature 2 Bool) r 2 :=
  Program.gate (Program.gate .empty ⟨.con false, Fin.elim0⟩) ⟨.con true, Fin.elim0⟩

/-- Wire renaming mapping prefix inputs `k < pref.length` to constant gates `0`/`1`, live inputs
`pref.length + i` to `.input i`, and gate `j` to `.gate (2 + j)`. -/
private def hardwireWire (pref : List Bool) {r g : ℕ} :
    Wire (pref.length + r) g → Wire r (2 + g)
  | .input k =>
    if hk : k.val < pref.length then
      if pref[k.val] then .gate ⟨1, by omega⟩ else .gate ⟨0, by omega⟩
    else .input ⟨k.val - pref.length, by omega⟩
  | .gate j => .gate ⟨2 + j.val, by omega⟩

private theorem hardwireWire_castSucc (pref : List Bool) {r g : ℕ}
    (w : Wire (pref.length + r) g) :
    hardwireWire pref (Wire.Renaming.castSucc.apply w) =
      Wire.Renaming.castSucc.apply (hardwireWire pref w) := by
  cases w with
  | input k =>
    simp only [Wire.Renaming.castSucc, Wire.Renaming.apply, Wire.elim_input, hardwireWire]
    split_ifs <;> rfl
  | gate j =>
    simp only [Wire.Renaming.castSucc, Wire.Renaming.apply, Wire.elim_gate, hardwireWire]
    rfl

/-- Hardwire `pref` into a straight-line program over `fullSignature 2 Bool`, prepending the two
constant gates `0 = false` and `1 = true`. -/
private def hardwireProgram (pref : List Bool) {r : ℕ} :
    {g : ℕ} → Program (fullSignature 2 Bool) (pref.length + r) g →
      Program (fullSignature 2 Bool) r (2 + g)
  | _, .empty => constBaseProgram r
  | _, .gate p line => (hardwireProgram pref p).gate (line.mapWires (hardwireWire pref))

/-- Hardwire a constant prefix `pref` into the first `pref.length` inputs of a
`fullSignature 2 Bool`
circuit, adding exactly `2` constant gates and increasing gate-graph treewidth by at most `2`. -/
private def hardwirePrefixB2 (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) :
    Circuit (fullSignature 2 Bool) r 1 where
  size := 2 + C.size
  program := hardwireProgram pref C.program
  outputs k := hardwireWire pref (C.outputs k)

private theorem trace_hardwireProgram (pref : List Bool) {r g : ℕ}
    (p : Program (fullSignature 2 Bool) (pref.length + r) g) (y : BitString r) :
    (hardwireProgram pref p).eval (fullInterpretation (k := 2)) y ⟨0, by omega⟩ = false ∧
    (hardwireProgram pref p).eval (fullInterpretation (k := 2)) y ⟨1, by omega⟩ = true ∧
    ∀ w : Wire (pref.length + r) g,
      (hardwireProgram pref p).trace (fullInterpretation (k := 2)) y (hardwireWire pref w) =
        p.trace (fullInterpretation (k := 2))
          (fun k => if hk : k.val < pref.length then pref[k.val]
            else y ⟨k.val - pref.length, by omega⟩) w := by
  induction p with
  | empty =>
    have h0 : (constBaseProgram r).eval (fullInterpretation (k := 2)) y ⟨0, by decide⟩ = false :=
      rfl
    have h1 : (constBaseProgram r).eval (fullInterpretation (k := 2)) y ⟨1, by decide⟩ = true := rfl
    refine ⟨h0, h1, fun w => ?_⟩
    cases w with
    | input k =>
      simp only [hardwireWire, Program.trace_input]
      split_ifs with hk hbit
      · change (constBaseProgram r).eval (fullInterpretation (k := 2)) y ⟨1, by decide⟩ = _
        rw [h1, hbit]
      · change (constBaseProgram r).eval (fullInterpretation (k := 2)) y ⟨0, by decide⟩ = _
        rw [h0, Bool.eq_false_iff.mpr hbit]
      · rfl
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    obtain ⟨h0, h1, hw⟩ := ih
    have h0' : (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
        ⟨0, by omega⟩ = false := by
      have heq : (⟨0, by omega⟩ : Fin (2 + (g + 1))) =
          Fin.castSucc ⟨0, by change 0 < 2 + g; omega⟩ := rfl
      rw [heq, hardwireProgram, Program.eval_gate_castSucc]
      exact h0
    have h1' : (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
        ⟨1, by omega⟩ = true := by
      have heq : (⟨1, by omega⟩ : Fin (2 + (g + 1))) =
          Fin.castSucc ⟨1, by change 1 < 2 + g; omega⟩ := rfl
      rw [heq, hardwireProgram, Program.eval_gate_castSucc]
      exact h1
    refine ⟨h0', h1', fun w => ?_⟩
    cases w with
    | input k =>
      simp only [hardwireWire, Program.trace_input]
      split_ifs with hk hbit
      · change (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
          ⟨1, by omega⟩ = _
        rw [h1', hbit]
      · change (hardwireProgram pref (p.gate line)).eval (fullInterpretation (k := 2)) y
          ⟨0, by omega⟩ = _
        rw [h0', Bool.eq_false_iff.mpr hbit]
      · rfl
    | gate j =>
      refine Fin.lastCases ?_ ?_ j
      · change (hardwireProgram pref p |>.gate (line.mapWires (hardwireWire pref))).eval
            (fullInterpretation (k := 2)) y (Fin.last (2 + g)) =
          (p.gate line).eval (fullInterpretation (k := 2)) _ (Fin.last g)
        rw [Program.eval_gate_last, Program.eval_gate_last]
        refine Line.eval_mapWires line (hardwireWire pref) _ _ _ _ _ fun u => ?_
        simpa only [Program.trace] using hw u
      · intro k
        change (hardwireProgram pref p |>.gate (line.mapWires (hardwireWire pref))).eval
            (fullInterpretation (k := 2)) y (Fin.castSucc ⟨2 + k.val, by omega⟩) =
          (p.gate line).eval (fullInterpretation (k := 2)) _ (Fin.castSucc k)
        rw [Program.eval_gate_castSucc, Program.eval_gate_castSucc]
        exact hw (.gate k)

private theorem eval_hardwirePrefixB2 (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) (y : BitString r) :
    (hardwirePrefixB2 pref C).eval (fullInterpretation (k := 2)) y 0 =
      C.eval (fullInterpretation (k := 2))
        (fun k => if hk : k.val < pref.length then pref[k.val]
          else y ⟨k.val - pref.length, by omega⟩) 0 :=
  (trace_hardwireProgram pref C.program y).2.2 (C.outputs 0)

private theorem lines_hardwireProgram_ge_two (pref : List Bool) {r g : ℕ}
    (p : Program (fullSignature 2 Bool) (pref.length + r) g) (j : Fin g) :
    (hardwireProgram pref p).lines ⟨2 + j.val, by omega⟩ =
      (p.lines j).mapWires (hardwireWire pref) := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g p line ih =>
    refine Fin.lastCases ?_ ?_ j
    · change (hardwireProgram pref p |>.gate (line.mapWires (hardwireWire pref))).lines
          (Fin.last (2 + g)) =
        ((p.gate line).lines (Fin.last g)).mapWires (hardwireWire pref)
      rw [Program.lines_gate_last, Program.lines_gate_last]
      refine Line.ext rfl ?_
      funext a
      exact (hardwireWire_castSucc pref (line.wires a)).symm
    · intro k
      change (hardwireProgram pref p |>.gate (line.mapWires (hardwireWire pref))).lines
          (Fin.castSucc ⟨2 + k.val, by omega⟩) =
        ((p.gate line).lines (Fin.castSucc k)).mapWires (hardwireWire pref)
      rw [Program.lines_gate_castSucc, Program.lines_gate_castSucc, ih k]
      refine Line.ext rfl ?_
      funext a
      exact (hardwireWire_castSucc pref ((p.lines k).wires a)).symm

/-- Hardwiring a constant prefix increases gate-graph treewidth by at most `2`. -/
private theorem treewidth_gateGraph_hardwirePrefixB2_le (pref : List Bool) {r : ℕ}
    (C : Circuit (fullSignature 2 Bool) (pref.length + r) 1) :
    (gateGraph (hardwirePrefixB2 pref C)).treewidth ≤ (gateGraph C).treewidth + 2 := by
  classical
  obtain ⟨m, D, hD⟩ := exists_width_eq_treewidth (G := gateGraph C)
  let N := (hardwirePrefixB2 pref C).size
  have hN : N = 2 + C.size := rfl
  let shift : Fin C.size → Fin N := fun j => ⟨2 + j.val, by omega⟩
  have hshift_inj : Function.Injective shift := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [shift] at this; omega)
  let b0 : Fin N := ⟨0, by omega⟩
  let b1 : Fin N := ⟨1, by omega⟩
  let newBag : Fin m → Finset (Fin N) := fun t =>
    insert b0 (insert b1 ((D.bag t).image shift))
  have hmem_newBag (t : Fin m) (v : Fin N) :
      v ∈ newBag t ↔ v = b0 ∨ v = b1 ∨ ∃ j ∈ D.bag t, shift j = v := by
    simp only [newBag, Finset.mem_insert, Finset.mem_image]
  have hlt2_mem (t : Fin m) (v : Fin N) (hv : v.val < 2) : v ∈ newBag t := by
    refine (hmem_newBag t v).mpr ?_
    rcases v with ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp only [] at hv; omega
  have hex_bag (v : Fin N) : ∃ t : Fin m, v ∈ newBag t := by
    by_cases hv : v.val < 2
    · obtain ⟨t0⟩ := D.isTree.connected.nonempty
      exact ⟨t0, hlt2_mem t0 v hv⟩
    · have hj : v.val - 2 < C.size := by have := v.isLt; omega
      obtain ⟨t, ht⟩ := D.exists_mem_bag ⟨v.val - 2, hj⟩
      exact ⟨t, (hmem_newBag t v).mpr
        (Or.inr (Or.inr ⟨⟨v.val - 2, hj⟩, ht, Fin.ext (by dsimp [shift]; omega)⟩))⟩
  have hpred_shift : ∀ (u v : Fin C.size),
      (∃ a : Fin
        ((fullSignature 2 Bool).Arity ((hardwirePrefixB2 pref C).program.lines (shift v)).op),
        ((hardwirePrefixB2 pref C).program.lines (shift v)).wires a = .gate (shift u)) →
      ∃ a : Fin ((fullSignature 2 Bool).Arity (C.program.lines v).op),
        (C.program.lines v).wires a = .gate u := by
    intro u v ⟨a, ha⟩
    have hline := lines_hardwireProgram_ge_two pref C.program v
    change (hardwireProgram pref C.program).lines (shift v) = _ at hline
    have ha' : ∃ a, ((C.program.lines v).mapWires (hardwireWire pref)).wires a = .gate (shift u) :=
      hline ▸ ⟨a, ha⟩
    obtain ⟨a₀, ha₀⟩ := ha'
    change hardwireWire pref ((C.program.lines v).wires a₀) = .gate (shift u) at ha₀
    cases hwa : (C.program.lines v).wires a₀ with
    | input k =>
      rw [hwa, hardwireWire] at ha₀
      split_ifs at ha₀
      · have := congrArg Fin.val (Wire.gate.inj ha₀); dsimp [shift] at this; omega
      · have := congrArg Fin.val (Wire.gate.inj ha₀); dsimp [shift] at this; omega
    | gate u' =>
      rw [hwa, hardwireWire] at ha₀
      have hu' : u' = u := hshift_inj (Wire.gate.inj ha₀)
      exact ⟨a₀, hu' ▸ hwa⟩
  let D' : (gateGraph (hardwirePrefixB2 pref C)).TreeDecomposition (Fin m) :=
    { tree := D.tree
      isTree := D.isTree
      bag := newBag
      exists_mem_bag := hex_bag
      exists_adj_mem_bag := fun u v huv => by
        by_cases hu : u.val < 2
        · obtain ⟨t, ht⟩ := hex_bag v
          exact ⟨t, hlt2_mem t u hu, ht⟩
        · by_cases hv : v.val < 2
          · obtain ⟨t, ht⟩ := hex_bag u
            exact ⟨t, ht, hlt2_mem t v hv⟩
          · have hu_lt : u.val - 2 < C.size := by have := u.isLt; omega
            have hv_lt : v.val - 2 < C.size := by have := v.isLt; omega
            let u' : Fin C.size := ⟨u.val - 2, hu_lt⟩
            let v' : Fin C.size := ⟨v.val - 2, hv_lt⟩
            have hu_eq : shift u' = u := Fin.ext (by dsimp [shift, u']; omega)
            have hv_eq : shift v' = v := Fin.ext (by dsimp [shift, v']; omega)
            have hadj : (gateGraph C).Adj u' v' := by
              rw [← hu_eq, ← hv_eq] at huv
              exact huv.imp (hpred_shift u' v') (hpred_shift v' u')
            obtain ⟨t, hut, hvt⟩ := D.exists_adj_mem_bag hadj
            exact ⟨t, (hmem_newBag t u).mpr (Or.inr (Or.inr ⟨u', hut, hu_eq⟩)),
              (hmem_newBag t v).mpr (Or.inr (Or.inr ⟨v', hvt, hv_eq⟩))⟩
      preconnected_bag := fun v => by
        by_cases hv : v.val < 2
        · rintro ⟨a, _⟩ ⟨b, _⟩
          obtain ⟨p⟩ := D.isTree.connected a b
          exact ⟨p.induce {t | v ∈ newBag t} fun t _ => hlt2_mem t v hv⟩
        · have hj : v.val - 2 < C.size := by have := v.isLt; omega
          let j : Fin C.size := ⟨v.val - 2, hj⟩
          have hv_eq : shift j = v := Fin.ext (by dsimp [shift, j]; omega)
          have heq : {t : Fin m | v ∈ newBag t} = {t : Fin m | j ∈ D.bag t} := by
            ext t
            change v ∈ newBag t ↔ j ∈ D.bag t
            rw [hmem_newBag]
            constructor
            · rintro (rfl | rfl | ⟨j', hj', heq'⟩)
              · exact absurd (by decide : (0 : ℕ) < 2) hv
              · exact absurd (by decide : (1 : ℕ) < 2) hv
              · exact (hshift_inj (heq'.trans hv_eq.symm)) ▸ hj'
            · intro hjt
              exact Or.inr (Or.inr ⟨j, hjt, hv_eq⟩)
          exact heq ▸ D.preconnected_bag j }
  have hwidth : D'.width ≤ D.width + 2 := by
    rw [TreeDecomposition.width_le_iff]
    intro t
    have h1 : (newBag t).card ≤ 2 + ((D.bag t).image shift).card :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans (by omega))
    have h2 : ((D.bag t).image shift).card ≤ (D.bag t).card := Finset.card_image_le
    have h3 : (D.bag t).card ≤ D.width + 1 := D.card_bag_le t
    change (newBag t).card ≤ D.width + 2 + 1
    omega
  exact (treewidth_le_width D').trans (hwidth.trans (by omega))


private theorem ofFn_pref_append {pref : List Bool} {r : ℕ} (y : BitString r) :
    (List.ofFn fun k : Fin (pref.length + r) =>
      if hk : k.val < pref.length then pref[k.val]
      else y ⟨k.val - pref.length, by omega⟩) = pref ++ List.ofFn y := by
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_append]) fun k hk₁ _ => ?_
  simp only [List.getElem_ofFn]
  by_cases hk : k < pref.length
  · simp only [hk, ↓reduceDIte, List.getElem_append_left hk]
  · simp only [hk, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_ofFn]


end HardwireAndWitness

/-! ### Part 4: Cut-bounded circuit CNF compiler and bit-packed Cook–Levin branching reduction -/

section CutBoundedCNFCompiler

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Cslib.BitonicSort
open Cslib.Complexity.CookLevin.Quasilinear

/-- Single step of capped deduplication: appends `w` if not present and `acc.length ≤ cap`. -/
private def dedupCapStep (cap : ℕ) (acc : List ℕ) (w : ℕ) : List ℕ :=
  if w ∈ acc then acc else if acc.length ≤ cap then acc ++ [w] else acc

/-- Deduplicate a list of wire indices, stopping once `cap + 1` distinct elements are collected.
Checking `(dedupCap cap l).length ≤ cap` certifies that `l` has at most `cap` distinct elements
and that `dedupCap cap l` contains every element of `l`. -/
private def dedupCap (cap : ℕ) (l : List ℕ) : List ℕ :=
  l.foldl (dedupCapStep cap) []

private theorem dedupCapStep_subset {cap : ℕ} {acc : List ℕ} {w x : ℕ}
    (hx : x ∈ dedupCapStep cap acc w) : x ∈ acc ∨ x = w := by
  unfold dedupCapStep at hx
  split_ifs at hx
  · exact Or.inl hx
  · simp only [List.mem_append, List.mem_singleton] at hx; exact hx
  · exact Or.inl hx

private theorem dedupCapStep_length_le {cap : ℕ} {acc : List ℕ} {w : ℕ}
    (h : acc.length ≤ cap + 1) : (dedupCapStep cap acc w).length ≤ cap + 1 := by
  unfold dedupCapStep
  split_ifs with h1 h2
  · exact h
  · simp only [List.length_append, List.length_singleton]; omega
  · exact h

private theorem dedupCapStep_length_mono {cap : ℕ} (acc : List ℕ) (w : ℕ) :
    acc.length ≤ (dedupCapStep cap acc w).length := by
  unfold dedupCapStep
  split_ifs <;> simp

private theorem mem_dedupCapStep_of_mem {cap : ℕ} {acc : List ℕ} {w x : ℕ} (hx : x ∈ acc) :
    x ∈ dedupCapStep cap acc w := by
  unfold dedupCapStep
  split_ifs
  · exact hx
  · exact List.mem_append_left _ hx
  · exact hx

private theorem dedupCapStep_nodup {cap : ℕ} {acc : List ℕ} {w : ℕ} (h : acc.Nodup) :
    (dedupCapStep cap acc w).Nodup := by
  unfold dedupCapStep
  split_ifs with h1 h2
  · exact h
  · rw [List.nodup_append]
    exact ⟨h, List.nodup_singleton w, fun a ha b hb => by
      rw [List.mem_singleton] at hb; subst hb; exact fun heq => h1 (heq ▸ ha)⟩
  · exact h

private theorem foldl_dedupCapStep_props (cap : ℕ) (l acc : List ℕ)
    (hnd : acc.Nodup) (hlen : acc.length ≤ cap + 1) :
    let res := l.foldl (dedupCapStep cap) acc
    res.Nodup ∧ res.length ≤ cap + 1 ∧ acc.length ≤ res.length ∧
    (∀ x ∈ res, x ∈ acc ∨ x ∈ l) ∧
    (res.length ≤ cap → ∀ x, x ∈ res ↔ x ∈ acc ∨ x ∈ l) ∧
    ((acc ++ l).toFinset.card ≤ cap → res.length ≤ cap) := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    refine ⟨hnd, hlen, le_rfl, fun x hx => Or.inl hx, fun _ x => by simp, fun hc => ?_⟩
    have hcard : acc.length = acc.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    omega
  | cons w l ih =>
    simp only [List.foldl_cons]
    have hnd' := dedupCapStep_nodup (cap := cap) (w := w) hnd
    have hlen' := dedupCapStep_length_le (cap := cap) (w := w) hlen
    have hmono := dedupCapStep_length_mono (cap := cap) acc w
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (dedupCapStep cap acc w) hnd' hlen'
    have hsub_fin : (dedupCapStep cap acc w ++ l).toFinset ⊆ (acc ++ w :: l).toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hx ⊢
      rcases hx with hx | hx
      · rcases dedupCapStep_subset hx with ha | rfl
        · exact Or.inl ha
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx)
    refine ⟨h1, h2, hmono.trans h3, fun x hx => ?_, fun hle x => ?_, fun hc =>
      h6 ((Finset.card_le_card hsub_fin).trans hc)⟩
    · rcases h4 x hx with ha | hl
      · rcases dedupCapStep_subset ha with ha' | rfl
        · exact Or.inl ha'
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem w hl)
    · have hacc_le : (dedupCapStep cap acc w).length ≤ cap := h3.trans hle
      have hmem_step : ∀ y, y ∈ dedupCapStep cap acc w ↔ y ∈ acc ∨ y = w := by
        intro y
        refine ⟨dedupCapStep_subset, ?_⟩
        rintro (hy | rfl)
        · exact mem_dedupCapStep_of_mem hy
        · unfold dedupCapStep at hacc_le ⊢
          split_ifs with hw hcap
          · exact hw
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · omega
      rw [h5 hle x, hmem_step x, List.mem_cons]
      tauto

private theorem dedupCap_nodup (cap : ℕ) (l : List ℕ) : (dedupCap cap l).Nodup :=
  (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).1

private theorem dedupCap_subset (cap : ℕ) (l : List ℕ) {x : ℕ} (hx : x ∈ dedupCap cap l) :
    x ∈ l := by
  rcases (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.1 x hx with h | h
  · exact nomatch h
  · exact h

private theorem mem_dedupCap_iff_of_le (cap : ℕ) (l : List ℕ) (hle : (dedupCap cap l).length ≤ cap)
    (x : ℕ) : x ∈ dedupCap cap l ↔ x ∈ l := by
  have h := (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.2.1 hle x
  simpa only [dedupCap, List.not_mem_nil, false_or] using h

private theorem dedupCap_length_le_of_card_le (cap : ℕ) (l : List ℕ) (hc : l.toFinset.card ≤ cap) :
    (dedupCap cap l).length ≤ cap :=
  (foldl_dedupCapStep_props cap l [] List.nodup_nil (Nat.zero_le _)).2.2.2.2.2 (by simpa using hc)

private theorem computableInPolyTime_dedupCap (cap : ℕ) :
    ComputableInPolyTime (dedupCap cap) (encList encNat) (encList encNat) := by
  open ComputableInPolyTime in
  let step : List ℕ × ℕ → List ℕ := fun p => dedupCapStep cap p.1 p.2
  have hstep : ComputableInPolyTime step (encProd (encList encNat) encNat) (encList encNat) := by
    have hacc := fst (encList encNat) encNat
    have hw := snd (encList encNat) encNat
    have hmem := decide_mem hacc hw
    have hle := unary_le' ((length encNat).comp hacc) (const cap)
    have happ := listAppend' hacc (hw.cons' (const []))
    exact (hmem.ite hacc (hle.ite happ hacc)).of_enc_eq fun p =>
      congrArg (encList encNat) (by simp only [step, dedupCapStep, decide_eq_true_eq,
        Function.comp_apply])
  refine (foldl_spec (encIn := encList encNat) (encA := encNat) (encB := encList encNat)
    (encL := encList encNat) id' (const []) hstep
    (invariant := fun l _ st => st.length ≤ cap + 1 ∧ ∀ x ∈ st, x ∈ l)
    (fun _ => ⟨Nat.zero_le _, fun _ h => nomatch h⟩)
    (fun l consumed st w hpre ⟨hlen, hsub⟩ => ⟨dedupCapStep_length_le hlen, fun x hx => by
      rcases dedupCapStep_subset hx with hst | rfl
      · exact hsub x hst
      · exact hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))⟩)
    (size := fun l => (cap + 1) * (2 * (encList encNat l).length + 1))
    (PolyBounded.of_forall_le (2 * (cap + 1) + 1) 1 fun l => by
      have h1 : 1 ≤ (encList encNat l).length + 1 := Nat.succ_pos _
      rw [pow_one]; nlinarith)
    (fun l _ st _ ⟨hlen, hsub⟩ => by
      have hlen_st := length_encList_le encNat st (b := (encList encNat l).length) fun x hx =>
        length_le_encList_of_mem encNat (hsub x hx)
      exact hlen_st.trans (Nat.mul_le_mul_right _ hlen))).1

/-- Raw dependency-table step for a single gate `(op, args)` at gate index `g`. -/
private def depTableStep (K_dep K_chk : ℕ) (par : ℕ × List ℕ)
    (st : Bool × List (List ℕ)) (elem : ((fullSignature 2 Bool).Op × List ℕ) × ℕ) :
    Bool × List (List ℕ) :=
  let (r, cut) := par
  let (ok, tbl) := st
  let (gate, g) := elem
  let raw := (gate.2.take 2).flatMap fun w => tbl.getD w []
  let childDeps := dedupCap K_chk raw
  if g ∈ cut then
    (ok && decide (childDeps.length ≤ K_chk), tbl ++ [[r + g]])
  else
    (ok && decide (childDeps.length ≤ K_dep),
      tbl ++ [if childDeps.length ≤ K_dep then childDeps else []])

/-- Build the cut-bounded boundary dependency table for a gate list `gates` on `r` inputs with cut
gate list `cut`, checking that every non-cut wire depends on at most `K_dep` boundary wires and
every cut gate's immediate inputs depend on at most `K_chk` boundary wires. -/
private def buildDepTable (K_dep K_chk : ℕ) (r : ℕ)
    (gates : List ((fullSignature 2 Bool).Op × List ℕ)) (cut : List ℕ) :
    Bool × List (List ℕ) :=
  (gates.zipIdx).foldl (depTableStep K_dep K_chk (r, cut))
    (true, (List.range r).map fun i => [i])

/-- Compute the cut-gate dependency list `childDeps` for gate `g` from a built `depTable`. -/
private def cutGateDeps (K_chk : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (tbl : List (List ℕ)) (g : ℕ) : List ℕ :=
  let gate := gates.getD g (.con false, [])
  dedupCap K_chk ((gate.2.take 2).flatMap fun w => tbl.getD w [])

/-- Map a boundary wire `.inl i` / `.inr j` to its raw wire number `< r + g`. -/
private def depWireToNat (r : ℕ) {g : ℕ} : Fin r ⊕ Fin g → ℕ
  | .inl i => i.val
  | .inr j => r + j.val

private theorem depWireToNat_injective (r g : ℕ) : Function.Injective (depWireToNat r (g := g)) :=
  by
  intro a b h
  rcases a with i | j <;> rcases b with i' | j' <;> simp only [depWireToNat] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private theorem buildDepTable_spec (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ) (Cut : Finset (Fin W.size))
    (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut) :
    let res := buildDepTable K_dep K_chk r W.code.1 cut
    res.2.length = r + W.size ∧
    (∀ w < r + W.size, (res.2.getD w []).length ≤ K_dep ∧
      ∀ u ∈ res.2.getD w [], u < r ∨ ∃ c ∈ cut, c < W.size ∧ u = r + c) ∧
    (res.1 = true ↔
      (∀ w : Wire r W.size, (residualWireDep W Cut w).card ≤ K_dep) ∧
      (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk)) ∧
    (res.1 = true →
      (∀ w : Wire r W.size, ∀ u : ℕ, u ∈ res.2.getD w.toNat [] ↔
        ∃ d ∈ residualWireDep W Cut w, depWireToNat r d = u) ∧
      (∀ j : Fin W.size, j ∈ Cut →
        (cutGateDeps K_chk W.code.1 res.2 j.val).length ≤ K_chk ∧
        ∀ u : ℕ, u ∈ cutGateDeps K_chk W.code.1 res.2 j.val ↔
          ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u)) := by
  have hlen_code : W.code.1.length = W.size := Circuit.length_code_fst W
  have hcode_get (j : Fin W.size) : W.code.1[j.val]'(by rw [hlen_code]; exact j.isLt) =
      (W.program.lines j).code := by
    have hlt : j.val < W.program.code.length := by rw [Program.length_code]; exact j.isLt
    change W.program.code[j.val]'hlt = _
    simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn, Fin.eta]
  have hargs_eq (j : Fin W.size) :
      (W.code.1[j.val]'(by rw [hlen_code]; exact j.isLt)).2.take 2 =
        List.ofFn fun a : Fin ((fullSignature 2 Bool).Arity (W.program.lines j).op) =>
          ((W.program.lines j).wires a).toNat := by
    rw [hcode_get j]
    have hlen_le : ((W.program.lines j).code).2.length ≤ 2 := by
      simp only [Line.code, List.length_ofFn]
      cases (W.program.lines j).op <;> simp [fullSignature]
    rw [List.take_of_length_le hlen_le]
    rfl
  -- Prefix invariant for the first `t ≤ W.size` gates
  have hinv (t : ℕ) (ht : t ≤ W.size) :
      let res := ((W.code.1.zipIdx).take t).foldl (depTableStep K_dep K_chk (r, cut))
        (true, (List.range r).map fun i => [i])
      res.2.length = r + t ∧
      (∀ w < r + t, (res.2.getD w []).length ≤ K_dep ∧
        ∀ u ∈ res.2.getD w [], u < r ∨ ∃ c ∈ cut, c < t ∧ u = r + c) ∧
      (res.1 = true ↔
        (∀ j : Fin W.size, j.val < t → j ∉ Cut → (residualWireDep W Cut (.gate j)).card ≤ K_dep) ∧
        (∀ j : Fin W.size, j.val < t → j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk)) ∧
      (res.1 = true →
        (∀ i : Fin r, ∀ u : ℕ, u ∈ res.2.getD i.val [] ↔ u = i.val) ∧
        (∀ j : Fin W.size, j.val < t → ∀ u : ℕ, u ∈ res.2.getD (r + j.val) [] ↔
          ∃ d ∈ residualWireDep W Cut (.gate j), depWireToNat r d = u)) := by
    induction t with
    | zero =>
      refine ⟨by simp, fun w hw => ?_, ?_, fun _ => ⟨fun i u => ?_, fun j hj => by omega⟩⟩
      · have hw' : w < r := by omega
        simp only [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range hw', Option.map_some, Option.getD_some,
          List.length_singleton, List.mem_singleton]
        exact ⟨hK1, fun u hu => Or.inl (hu ▸ hw')⟩
      · simp only [List.take_zero, List.foldl_nil, true_iff]
        exact ⟨fun _ hj => by omega, fun _ hj => by omega⟩
      · simp only [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          List.mem_singleton]
    | succ t ih =>
      have ht_lt : t < W.size := by omega
      have ht_code : t < W.code.1.length := by rw [hlen_code]; exact ht_lt
      have ht_zip : t < (W.code.1.zipIdx).length := by simp [hlen_code, ht_lt]
      obtain ⟨hL, hbd, hok_iff, hdom⟩ := ih (by omega)
      set prev := ((W.code.1.zipIdx).take t).foldl (depTableStep K_dep K_chk (r, cut))
        (true, (List.range r).map fun i => [i])
      have htake : (W.code.1.zipIdx).take (t + 1) =
          (W.code.1.zipIdx).take t ++ [(W.code.1[t]'ht_code, t)] := by
        rw [List.take_succ_eq_append_getElem ht_zip]
        simp only [List.getElem_zipIdx, zero_add]
      let j : Fin W.size := ⟨t, ht_lt⟩
      let raw := ((W.code.1[t]'ht_code).2.take 2).flatMap fun w => prev.2.getD w []
      let childDeps := dedupCap K_chk raw
      have hchild_sub : ∀ u ∈ childDeps, u < r ∨ ∃ c ∈ cut, c < t + 1 ∧ u = r + c := by
        intro u hu
        have hu' := dedupCap_subset K_chk raw hu
        simp only [raw, List.mem_flatMap] at hu'
        obtain ⟨w, hw_mem, hu_w⟩ := hu'
        by_cases hwr : w < r + t
        · rcases (hbd w hwr).2 u hu_w with h1 | ⟨c, hc, hct, rfl⟩
          · exact Or.inl h1
          · exact Or.inr ⟨c, hc, by omega, rfl⟩
        · have hnone : prev.2.getD w [] = [] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hnone] at hu_w; exact nomatch hu_w
      have hraw_eq (hprev : prev.1 = true) :
          ∀ u : ℕ, u ∈ raw ↔ ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u := by
        obtain ⟨hin, hgt⟩ := hdom hprev
        intro u
        have htake_j : (W.code.1[t]'ht_code).2.take 2 =
            List.ofFn fun a : Fin ((fullSignature 2 Bool).Arity (W.program.lines j).op) =>
              ((W.program.lines j).wires a).toNat := hargs_eq j
        simp only [raw, htake_j, List.mem_flatMap, List.mem_ofFn, gateCheckWireDep,
          Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, hu⟩
          cases hwa : (W.program.lines j).wires a with
          | input i =>
            rw [hwa] at hu
            have hiu : u = i.val := (hin i u).mp hu
            exact ⟨.inl i,
              ⟨a, by rw [hwa, residualWireDep_input]; exact Finset.mem_singleton_self _⟩,
              hiu.symm⟩
          | gate j' =>
            rw [hwa] at hu
            have hj'_lt : j'.val < t := W.program.lt_of_lines_wires_eq_gate j a j' hwa
            obtain ⟨d, hd, hdu⟩ := (hgt j' hj'_lt u).mp hu
            exact ⟨d, ⟨a, by rw [hwa]; exact hd⟩, hdu⟩
        · rintro ⟨d, ⟨a, hd⟩, rfl⟩
          refine ⟨((W.program.lines j).wires a).toNat, ⟨a, rfl⟩, ?_⟩
          cases hwa : (W.program.lines j).wires a with
          | input i =>
            rw [hwa, residualWireDep_input, Finset.mem_singleton] at hd
            subst hd
            exact (hin i i.val).mpr rfl
          | gate j' =>
            rw [hwa] at hd
            have hj'_lt : j'.val < t := W.program.lt_of_lines_wires_eq_gate j a j' hwa
            exact (hgt j' hj'_lt _).mpr ⟨d, hd, rfl⟩
      have hraw_card (hprev : prev.1 = true) :
          raw.toFinset.card = (gateCheckWireDep W Cut j).card := by
        have heq : raw.toFinset = (gateCheckWireDep W Cut j).image (depWireToNat r) := by
          ext u
          simp only [List.mem_toFinset, Finset.mem_image, hraw_eq hprev]
        rw [heq, Finset.card_image_of_injective _ (depWireToNat_injective r W.size)]
      have hstep_eq : ((W.code.1.zipIdx).take (t + 1)).foldl (depTableStep K_dep K_chk (r, cut))
            (true, (List.range r).map fun i => [i]) =
          depTableStep K_dep K_chk (r, cut) prev (W.code.1[t]'ht_code, t) := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hstep_eq]
      dsimp only [depTableStep]
      change let res :=
          if t ∈ cut then (prev.1 && decide (childDeps.length ≤ K_chk), prev.2 ++ [[r + t]])
          else (prev.1 && decide (childDeps.length ≤ K_dep),
            prev.2 ++ [if childDeps.length ≤ K_dep then childDeps else []]); _
      have hget_append (entry : List ℕ) (w : ℕ) (hw : w < r + (t + 1)) :
          (prev.2 ++ [entry]).getD w [] =
            if w = r + t then entry else prev.2.getD w [] := by
        by_cases hwt : w = r + t
        · subst hwt
          rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [hL]),
            List.getElem_append_right (by omega)]
          simp [hL]
        · rw [ite_eq_right hwt, List.getD_append _ _ _ _ (by omega)]
      by_cases hj_cut : t ∈ cut
      · have hj_Cut : j ∈ Cut := (hcut_iff j).mp hj_cut
        simp only [hj_cut, ↓reduceIte]
        refine ⟨by simp [hL]; omega, fun w hw => ?_, ?_, fun hok => ?_⟩
        · rw [hget_append _ w hw]
          split_ifs with hwt
          · simp only [List.length_singleton, List.mem_singleton]
            exact ⟨hK1, fun u hu => Or.inr ⟨t, hj_cut, by omega, hu⟩⟩
          · obtain ⟨h1, h2⟩ := hbd w (by omega)
            exact ⟨h1, fun u hu => (h2 u hu).imp id fun ⟨c, hc, hct, heq⟩ => ⟨c, hc, by omega, heq⟩⟩
        · rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, hlen_c⟩
            have hprev : prev.1 = true := hok_iff.mpr ⟨h1, h2⟩
            refine ⟨fun k hk hk_not => h1 k (by
              have hne : k.val ≠ t := fun heq => hk_not (by
                have : k = j := Fin.ext heq; exact this ▸ hj_Cut)
              omega) hk_not, fun k hk hk_cut => ?_⟩
            by_cases hkt : k.val = t
            · have hkj : k = j := Fin.ext hkt
              subst hkj
              rw [← hraw_card hprev]
              have hsub : raw.toFinset ⊆ childDeps.toFinset := fun u hu =>
                List.mem_toFinset.mpr ((mem_dedupCap_iff_of_le K_chk raw hlen_c u).mpr
                  (List.mem_toFinset.mp hu))
              exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen_c)
            · exact h2 k (by omega) hk_cut
          · rintro ⟨h1, h2⟩
            have hprev_true : prev.1 = true := hok_iff.mpr
              ⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩
            refine ⟨⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩, ?_⟩
            exact dedupCap_length_le_of_card_le K_chk raw
              ((hraw_card hprev_true).trans_le (h2 j (by dsimp [j]; omega) hj_Cut))
        · rw [Bool.and_eq_true] at hok
          obtain ⟨hin, hgt⟩ := hdom hok.1
          refine ⟨fun i u => ?_, fun k hk u => ?_⟩
          · rw [hget_append _ i.val (by omega), ite_eq_right (by omega)]
            exact hin i u
          · rw [hget_append _ (r + k.val) (by omega)]
            by_cases hkt : k.val = t
            · have hkj : k = j := Fin.ext hkt
              subst hkj
              rw [ite_eq_left rfl, List.mem_singleton, residualWireDep_gate_of_mem W Cut hj_Cut]
              simp only [Finset.mem_singleton, exists_eq_left, depWireToNat, j]
              exact eq_comm
            · rw [ite_eq_right (by omega)]
              exact hgt k (by omega) u
      · have hj_notCut : j ∉ Cut := fun h => hj_cut ((hcut_iff j).mpr h)
        simp only [hj_cut, ↓reduceIte]
        have hres_eq_chk : residualWireDep W Cut (.gate j) = gateCheckWireDep W Cut j :=
          residualWireDep_gate_of_notMem W Cut hj_notCut
        refine ⟨by simp [hL]; omega, fun w hw => ?_, ?_, fun hok => ?_⟩
        · rw [hget_append _ w hw]
          split_ifs with hwt hle
          · exact ⟨hle, hchild_sub⟩
          · simp
          · obtain ⟨h1, h2⟩ := hbd w (by omega)
            exact ⟨h1, fun u hu => (h2 u hu).imp id fun ⟨c, hc, hct, heq⟩ => ⟨c, hc, by omega, heq⟩⟩
        · rw [Bool.and_eq_true, decide_eq_true_eq, hok_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, hlen_c⟩
            have hprev : prev.1 = true := hok_iff.mpr ⟨h1, h2⟩
            refine ⟨fun k hk hk_not => ?_, fun k hk hk_cut => h2 k (by
              have hne : k.val ≠ t := fun heq => hj_notCut (by
                have : k = j := Fin.ext heq; exact this ▸ hk_cut)
              omega) hk_cut⟩
            by_cases hkt : k.val = t
            · have hkj : k = j := Fin.ext hkt
              subst hkj
              rw [hres_eq_chk, ← hraw_card hprev]
              have hsub : raw.toFinset ⊆ childDeps.toFinset := fun u hu =>
                List.mem_toFinset.mpr ((mem_dedupCap_iff_of_le K_chk raw (hlen_c.trans hK) u).mpr
                  (List.mem_toFinset.mp hu))
              exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans hlen_c)
            · exact h1 k (by omega) hk_not
          · rintro ⟨h1, h2⟩
            have hprev_true : prev.1 = true := hok_iff.mpr
              ⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩
            refine ⟨⟨fun k hk => h1 k (by omega), fun k hk => h2 k (by omega)⟩, ?_⟩
            have hcard_le : raw.toFinset.card ≤ K_dep :=
              (hraw_card hprev_true).trans_le (hres_eq_chk ▸ h1 j (by dsimp [j]; omega) hj_notCut)
            have hsub : childDeps.toFinset ⊆ raw.toFinset := fun u hu =>
              List.mem_toFinset.mpr (dedupCap_subset K_chk raw (List.mem_toFinset.mp hu))
            rw [← List.toFinset_card_of_nodup (dedupCap_nodup K_chk raw)]
            exact (Finset.card_le_card hsub).trans hcard_le
        · rw [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨hin, hgt⟩ := hdom hok.1
          refine ⟨fun i u => ?_, fun k hk u => ?_⟩
          · rw [hget_append _ i.val (by omega), ite_eq_right (by omega)]
            exact hin i u
          · rw [hget_append _ (r + k.val) (by omega)]
            by_cases hkt : k.val = t
            · have hkj : k = j := Fin.ext hkt
              subst hkj
              rw [ite_eq_left rfl, ite_eq_left hok.2, hres_eq_chk,
                mem_dedupCap_iff_of_le K_chk raw (hok.2.trans hK), hraw_eq hok.1]
            · rw [ite_eq_right (by omega)]
              exact hgt k (by omega) u
  have htake_all : (W.code.1.zipIdx).take W.size = W.code.1.zipIdx := by
    rw [List.take_of_length_le (by simp [hlen_code])]
  obtain ⟨hL, hbd, hok_iff, hdom⟩ := hinv W.size le_rfl
  rw [htake_all] at hL hbd hok_iff hdom
  refine ⟨hL, hbd, ?_, fun hok => ?_⟩
  · change (List.foldl (depTableStep K_dep K_chk (r, cut)) _ W.code.1.zipIdx).1 = true ↔ _
    rw [hok_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun w => ?_, fun j hj => h2 j j.isLt hj⟩
      cases w with
      | input i => rw [residualWireDep_input, Finset.card_singleton]; exact hK1
      | gate j =>
        by_cases hj : j ∈ Cut
        · rw [residualWireDep_gate_of_mem W Cut hj, Finset.card_singleton]; exact hK1
        · exact h1 j j.isLt hj
    · rintro ⟨h1, h2⟩
      exact ⟨fun j _ _ => h1 (.gate j), fun j _ hj => h2 j hj⟩
  · obtain ⟨hin, hgt⟩ := hdom hok
    have hwire : ∀ w : Wire r W.size, ∀ u : ℕ,
        u ∈ (buildDepTable K_dep K_chk r W.code.1 cut).2.getD w.toNat [] ↔
          ∃ d ∈ residualWireDep W Cut w, depWireToNat r d = u := by
      intro w u
      cases w with
      | input i =>
        rw [Wire.toNat_input]
        change u ∈ (List.foldl (depTableStep K_dep K_chk (r,
          cut)) _ W.code.1.zipIdx).2.getD i.val [] ↔ _
        rw [hin i u, residualWireDep_input]
        simp only [Finset.mem_singleton, exists_eq_left, depWireToNat]
        exact eq_comm
      | gate j =>
        rw [Wire.toNat_gate]
        exact hgt j j.isLt u
    refine ⟨hwire, fun j hj => ?_⟩
    have hj_code : j.val < W.code.1.length := by rw [hlen_code]; exact j.isLt
    have hgate_eq : W.code.1.getD j.val (.con false, []) = W.code.1[j.val]'hj_code :=
      List.getD_eq_getElem _ _ hj_code
    set raw_j := ((W.code.1[j.val]'hj_code).2.take 2).flatMap fun w =>
      (buildDepTable K_dep K_chk r W.code.1 cut).2.getD w []
    have hraw_j : ∀ u : ℕ, u ∈ raw_j ↔ ∃ d ∈ gateCheckWireDep W Cut j, depWireToNat r d = u := by
      intro u
      have htake_j := hargs_eq j
      simp only [raw_j, htake_j, List.mem_flatMap, List.mem_ofFn, gateCheckWireDep,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, hu⟩
        obtain ⟨d, hd, hdu⟩ := (hwire ((W.program.lines j).wires a) u).mp hu
        exact ⟨d, ⟨a, hd⟩, hdu⟩
      · rintro ⟨d, ⟨a, hd⟩, rfl⟩
        exact ⟨((W.program.lines j).wires a).toNat, ⟨a, rfl⟩,
          (hwire ((W.program.lines j).wires a) _).mpr ⟨d, hd, rfl⟩⟩
    have hcard_j : raw_j.toFinset.card ≤ K_chk := by
      have heq : raw_j.toFinset = (gateCheckWireDep W Cut j).image (depWireToNat r) := by
        ext u; simp only [List.mem_toFinset, Finset.mem_image, hraw_j]
      rw [heq, Finset.card_image_of_injective _ (depWireToNat_injective r W.size)]
      exact (hok_iff.mp hok).2 j j.isLt hj
    have hlen_j : (dedupCap K_chk raw_j).length ≤ K_chk :=
      dedupCap_length_le_of_card_le K_chk raw_j hcard_j
    simpa only [cutGateDeps, hgate_eq] using
      ⟨hlen_j, fun u => (mem_dedupCap_iff_of_le K_chk raw_j hlen_j u).trans (hraw_j u)⟩

/-! #### Residual evaluation and cut-bounded `K_width`-CNF template -/

/-- Evaluate a `FullOp 2 Bool` gate on two Boolean inputs. -/
private def evalFullOp2 (op : (fullSignature 2 Bool).Op) (a b : Bool) : Bool :=
  match op with
  | .con v => v
  | .fn f => f (fun i => if i.val = 0 then a else b)

/-- Semantic residual evaluation of a wire `w` in `W` given cut values `z` on `Cut` and inputs
`y`. -/
private def residualEvalB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) :
    Wire r W.size → Bool
  | .input i => y i
  | .gate j =>
    if j ∈ Cut then z j
    else fullInterpretation (k := 2) (W.program.lines j).op
      fun a => residualEvalB2 W Cut z y ((W.program.lines j).wires a)
termination_by w => wireRank w
decreasing_by exact wireRank_lines_lt W.program j a

/-- Semantic gate check at gate `j`: evaluates `j` from its children under `residualEvalB2`
without short-circuiting at `j` itself. -/
private def gateCheckB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) (j : Fin W.size) :
    Bool :=
  fullInterpretation (k := 2) (W.program.lines j).op
    fun a => residualEvalB2 W Cut z y ((W.program.lines j).wires a)

private theorem residualEvalB2_input {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r) (i : Fin r) :
    residualEvalB2 W Cut z y (.input i) = y i := by
  rw [residualEvalB2]

private theorem residualEvalB2_gate_of_mem {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r)
    {j : Fin W.size} (hj : j ∈ Cut) :
    residualEvalB2 W Cut z y (.gate j) = z j := by
  rw [residualEvalB2]
  exact ite_eq_left hj

private theorem residualEvalB2_gate_of_notMem {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (z : Fin W.size → Bool) (y : BitString r)
    {j : Fin W.size} (hj : j ∉ Cut) :
    residualEvalB2 W Cut z y (.gate j) = gateCheckB2 W Cut z y j := by
  rw [residualEvalB2]
  exact ite_eq_right hj

/-- Fixed-point equivalence for cut-gate guessing in `W`. -/
private theorem eval_eq_iff_exists_cutAssign {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (Cut : Finset (Fin W.size)) (y : BitString r) (target : Bool) :
    W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin W.size → Bool,
        residualEvalB2 W Cut z y (W.outputs 0) = target ∧
        ∀ j ∈ Cut, gateCheckB2 W Cut z y j = z j := by
  have htrace_gate (j : Fin W.size) :
      W.program.trace (fullInterpretation (k := 2)) y (.gate j) =
        fullInterpretation (k := 2) (W.program.lines j).op
          fun a => W.program.trace (fullInterpretation (k := 2)) y ((W.program.lines j).wires a) :=
    (W.program.lines_eval (fullInterpretation (k := 2)) y j).symm
  constructor
  · intro hev
    let z : Fin W.size → Bool := fun j => W.program.eval (fullInterpretation (k := 2)) y j
    have hres : ∀ w : Wire r W.size,
        residualEvalB2 W Cut z y w = W.program.trace (fullInterpretation (k := 2)) y w := by
      intro w
      cases w with
      | input i => exact residualEvalB2_input W Cut z y i
      | gate j =>
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          by_cases hj : j ∈ Cut
          · rw [residualEvalB2_gate_of_mem W Cut z y hj]; rfl
          · rw [residualEvalB2_gate_of_notMem W Cut z y hj, gateCheckB2, htrace_gate]
            refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a =>
              ?_)
            cases hwa : (W.program.lines j).wires a with
            | input i => exact residualEvalB2_input W Cut z y i
            | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)
    refine ⟨z, (hres (W.outputs 0)).trans hev, fun j _ => ?_⟩
    rw [gateCheckB2]
    change fullInterpretation (k := 2) (W.program.lines j).op _ =
      W.program.trace (fullInterpretation (k := 2)) y (.gate j)
    rw [htrace_gate]
    exact congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a => hres _)
  · rintro ⟨z, hout, hcons⟩
    have hres : ∀ w : Wire r W.size,
        residualEvalB2 W Cut z y w = W.program.trace (fullInterpretation (k := 2)) y w := by
      intro w
      cases w with
      | input i => exact residualEvalB2_input W Cut z y i
      | gate j =>
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          have hstep : gateCheckB2 W Cut z y j =
              W.program.trace (fullInterpretation (k := 2)) y (.gate j) := by
            rw [gateCheckB2, htrace_gate]
            refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a =>
              ?_)
            cases hwa : (W.program.lines j).wires a with
            | input i => exact residualEvalB2_input W Cut z y i
            | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)
          by_cases hj : j ∈ Cut
          · rw [residualEvalB2_gate_of_mem W Cut z y hj, ← hcons j hj, hstep]
          · rw [residualEvalB2_gate_of_notMem W Cut z y hj, hstep]
    rw [Circuit.eval, Function.comp_apply, ← hres (W.outputs 0)]
    exact hout

/-- Look up wire `w` in a boundary association list `env`, defaulting to `false`. -/
private def lookupEnv (env : List (ℕ × Bool)) (w : ℕ) : Bool :=
  env.foldl (fun acc p => if p.1 = w then p.2 else acc) false

private theorem lookupEnv_eq_of_forall_eq {S : List ℕ} {a : List Bool} {f : ℕ → Bool}
    (hlen : S.length = a.length)
    (hagree : ∀ i (hi : i < S.length), f S[i] = a[i]'(hlen ▸ hi))
    {w : ℕ} (hw : w ∈ S) :
    lookupEnv (S.zip a) w = f w := by
  have hgen : ∀ (l : List (ℕ × Bool)) (init : Bool),
      (∀ p ∈ l, p.2 = f p.1) →
      (∃ p ∈ l, p.1 = w) →
      l.foldl (fun acc p => if p.1 = w then p.2 else acc) init = f w := by
    intro l
    induction l with
    | nil => intro _ _ ⟨_, h, _⟩; exact nomatch h
    | cons p l ih =>
      intro init hall hex
      rw [List.foldl_cons]
      by_cases hrest : ∃ q ∈ l, q.1 = w
      · exact ih _ (fun q hq => hall q (List.mem_cons_of_mem p hq)) hrest
      · have hp : p.1 = w := by
          rcases hex with ⟨q, hq, hqw⟩
          rcases List.mem_cons.mp hq with rfl | hql
          · exact hqw
          · exact absurd ⟨q, hql, hqw⟩ hrest
        rw [ite_eq_left hp, hall p List.mem_cons_self, hp]
        clear ih hex hall
        induction l with
        | nil => rfl
        | cons q l ihl =>
          have hne : q.1 ≠ w := fun h => hrest ⟨q, List.mem_cons_self, h⟩
          rw [List.foldl_cons, ite_eq_right hne]
          exact ihl fun ⟨q', hq', heq⟩ => hrest ⟨q', List.mem_cons_of_mem q hq', heq⟩
  refine hgen (S.zip a) false ?_ ?_
  · intro p hp
    obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
    have hiS : i < S.length := by simp only [List.length_zip, hlen, min_self] at hi; omega
    have hp1 : p.1 = S[i] := by simpa [List.getElem_zip] using congrArg Prod.fst hp_eq.symm
    have hp2 : p.2 = a[i]'(hlen ▸ hiS) := by
      simpa [List.getElem_zip] using congrArg Prod.snd hp_eq.symm
    rw [hp1, hp2, hagree i hiS]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    refine ⟨(S[i], a[i]'(hlen ▸ hi)), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip, hlen, min_self]; exact hlen ▸ hi, by simp⟩

/-- Step function for evaluating a gate list with cut overrides read from `env`. -/
private def evalCodeCutStep (par : ℕ × List ℕ × List (ℕ × Bool))
    (vals : List Bool) (elem : ((fullSignature 2 Bool).Op × List ℕ) × ℕ) : List Bool :=
  let (r, cut, env) := par
  let (gate, g) := elem
  let v :=
    if g ∈ cut then lookupEnv env (r + g)
    else evalFullOp2 gate.1 (vals.getD (gate.2.getD 0 0) false) (vals.getD (gate.2.getD 1 0) false)
  vals ++ [v]

/-- Evaluate a gate list on `r` inputs with cut overrides from `env`. -/
private def evalCodeCut (r : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (cut : List ℕ) (env : List (ℕ × Bool)) : List Bool :=
  (gates.zipIdx).foldl (evalCodeCutStep (r, cut, env)) ((List.range r).map (lookupEnv env))

/-- Evaluate gate `g` from its children's cut-overridden values without overriding `g` itself. -/
private def gateCheckCodeCut (r : ℕ) (gates : List ((fullSignature 2 Bool).Op × List ℕ))
    (cut : List ℕ) (env : List (ℕ × Bool)) (g : ℕ) : Bool :=
  let vals := evalCodeCut r gates cut env
  let gate := gates.getD g (.con false, [])
  evalFullOp2 gate.1 (vals.getD (gate.2.getD 0 0) false) (vals.getD (gate.2.getD 1 0) false)

private theorem evalFullOp2_line_code {r g : ℕ} (line : Line (fullSignature 2 Bool) r g)
    (vals : List Bool) (f : Wire r g → Bool)
    (hvals : ∀ a : Fin ((fullSignature 2 Bool).Arity line.op),
      vals.getD (line.wires a).toNat false = f (line.wires a)) :
    evalFullOp2 line.code.1 (vals.getD (line.code.2.getD 0 0) false)
        (vals.getD (line.code.2.getD 1 0) false) =
      fullInterpretation (k := 2) line.op (fun a => f (line.wires a)) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | con v => rfl
  | fn fn =>
    let l : Line (fullSignature 2 Bool) r g := ⟨.fn fn, wires⟩
    have h0 : 0 < (fullSignature 2 Bool).Arity (.fn fn) := by simp [fullSignature]
    have h1 : 1 < (fullSignature 2 Bool).Arity (.fn fn) := by simp [fullSignature]
    have hg0 : l.code.2.getD 0 0 = (wires ⟨0, h0⟩).toNat := by
      simp [l, Line.code, List.getD_eq_getElem?_getD, h0]
    have hg1 : l.code.2.getD 1 0 = (wires ⟨1, h1⟩).toNat := by
      simp [l, Line.code, List.getD_eq_getElem?_getD, h1]
    change evalFullOp2 (.fn fn) (vals.getD (l.code.2.getD 0 0) false)
      (vals.getD (l.code.2.getD 1 0) false) = fn (fun a => f (wires a))
    rw [hg0, hg1, hvals ⟨0, h0⟩, hvals ⟨1, h1⟩, evalFullOp2]
    congr 1
    funext ⟨k, hk⟩
    rcases k with _ | _ | k
    · rfl
    · rfl
    · omega

private theorem evalCodeCut_eq_residualEvalB2 {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1)
    (cut : List ℕ) (Cut : Finset (Fin W.size)) (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut)
    (z : Fin W.size → Bool) (y : BitString r) (env : List (ℕ × Bool)) :
    (evalCodeCut r W.code.1 cut env).length = r + W.size ∧
    (∀ w : Wire r W.size,
      (∀ d ∈ residualWireDep W Cut w,
        lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      (evalCodeCut r W.code.1 cut env).getD w.toNat false = residualEvalB2 W Cut z y w) ∧
    (∀ j : Fin W.size,
      (∀ d ∈ gateCheckWireDep W Cut j,
        lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      gateCheckCodeCut r W.code.1 cut env j.val = gateCheckB2 W Cut z y j) := by
  have hlen_code : W.code.1.length = W.size := Circuit.length_code_fst W
  have hcode_get (j : Fin W.size) : W.code.1[j.val]'(by rw [hlen_code]; exact j.isLt) =
      (W.program.lines j).code := by
    have hlt : j.val < W.program.code.length := by rw [Program.length_code]; exact j.isLt
    change W.program.code[j.val]'hlt = _
    simp only [Program.code_eq_ofFn_lines, List.getElem_ofFn, Fin.eta]
  have hpref (t : ℕ) (ht : t ≤ W.size) :
      let vals := ((W.code.1.zipIdx).take t).foldl (evalCodeCutStep (r, cut, env))
        ((List.range r).map (lookupEnv env))
      vals.length = r + t ∧
      (∀ i : Fin r, vals.getD i.val false = lookupEnv env i.val) ∧
      (∀ j : Fin W.size, j.val < t →
        (∀ d ∈ residualWireDep W Cut (.gate j),
          lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
        vals.getD (r + j.val) false = residualEvalB2 W Cut z y (.gate j)) := by
    induction t with
    | zero =>
      refine ⟨by simp, fun i => ?_, fun _ hj => by omega⟩
      simp [List.getD_eq_getElem?_getD, i.isLt]
    | succ t ih =>
      have ht_lt : t < W.size := by omega
      have ht_code : t < W.code.1.length := by rw [hlen_code]; exact ht_lt
      have ht_zip : t < (W.code.1.zipIdx).length := by simp [hlen_code, ht_lt]
      obtain ⟨hL, hin, hgt⟩ := ih (by omega)
      set prev := ((W.code.1.zipIdx).take t).foldl (evalCodeCutStep (r, cut, env))
        ((List.range r).map (lookupEnv env))
      have htake : (W.code.1.zipIdx).take (t + 1) =
          (W.code.1.zipIdx).take t ++ [(W.code.1[t]'ht_code, t)] := by
        rw [List.take_succ_eq_append_getElem ht_zip]
        simp only [List.getElem_zipIdx, zero_add]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [evalCodeCutStep]
      have hget_app (b : Bool) (w : ℕ) (hw : w < r + (t + 1)) :
          (prev ++ [b]).getD w false = if w = r + t then b else prev.getD w false := by
        by_cases hwt : w = r + t
        · subst hwt
          rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [hL]),
            List.getElem_append_right (by omega)]
          simp [hL]
        · rw [ite_eq_right hwt, List.getD_append _ _ _ _ (by omega)]
      refine ⟨by change (prev ++ [_]).length = r + (t + 1); simp [hL]; omega, fun i => ?_,
        fun k hk hag => ?_⟩
      · rw [hget_app _ i.val (by omega), ite_eq_right (by omega)]
        exact hin i
      · rw [hget_app _ (r + k.val) (by omega)]
        by_cases hkt : k.val = t
        · have hkj : k = ⟨t, ht_lt⟩ := Fin.ext hkt
          subst hkj
          rw [ite_eq_left rfl]
          by_cases hcut : t ∈ cut
          · have hCut : (⟨t, ht_lt⟩ : Fin W.size) ∈ Cut := (hcut_iff ⟨t, ht_lt⟩).mp hcut
            rw [ite_eq_left hcut, residualEvalB2_gate_of_mem W Cut z y hCut]
            have := hag (.inr ⟨t, ht_lt⟩) (by rw [residualWireDep_gate_of_mem W Cut hCut]; simp)
            simpa only [depWireToNat, Sum.elim_inr] using this
          · have hnotCut : (⟨t, ht_lt⟩ : Fin W.size) ∉ Cut :=
              fun h => hcut ((hcut_iff ⟨t, ht_lt⟩).mpr h)
            rw [ite_eq_right hcut, residualEvalB2_gate_of_notMem W Cut z y hnotCut, gateCheckB2,
              hcode_get ⟨t, ht_lt⟩]
            refine evalFullOp2_line_code (W.program.lines ⟨t, ht_lt⟩) prev
              (residualEvalB2 W Cut z y) fun a => ?_
            have hsub : ∀ d ∈ residualWireDep W Cut ((W.program.lines ⟨t, ht_lt⟩).wires a),
                lookupEnv env (depWireToNat r d) = Sum.elim y z d := fun d hd =>
              hag d (by
                rw [residualWireDep_gate_of_notMem W Cut hnotCut]
                exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hd⟩)
            cases hwa : (W.program.lines ⟨t, ht_lt⟩).wires a with
            | input i =>
              rw [Wire.toNat_input, hin i, residualEvalB2_input]
              have := hsub (.inl i) (by rw [hwa, residualWireDep_input]; simp)
              simpa only [depWireToNat, Sum.elim_inl] using this
            | gate j' =>
              rw [Wire.toNat_gate]
              exact hgt j' (W.program.lt_of_lines_wires_eq_gate ⟨t, ht_lt⟩ a j' hwa)
                (by rwa [← hwa])
        · rw [ite_eq_right (by omega)]
          exact hgt k (by omega) hag
  have htake_all : (W.code.1.zipIdx).take W.size = W.code.1.zipIdx := by
    rw [List.take_of_length_le (by simp [hlen_code])]
  obtain ⟨hL, hin, hgt⟩ := hpref W.size le_rfl
  rw [htake_all] at hL hin hgt
  have hwire : ∀ w : Wire r W.size,
      (∀ d ∈ residualWireDep W Cut w, lookupEnv env (depWireToNat r d) = Sum.elim y z d) →
      (evalCodeCut r W.code.1 cut env).getD w.toNat false = residualEvalB2 W Cut z y w := by
    intro w hag
    cases w with
    | input i =>
      rw [Wire.toNat_input, residualEvalB2_input, evalCodeCut, hin i]
      have := hag (.inl i) (by rw [residualWireDep_input]; simp)
      simpa only [depWireToNat, Sum.elim_inl] using this
    | gate j => exact hgt j j.isLt hag
  refine ⟨hL, hwire, fun j hag => ?_⟩
  have hj_code : j.val < W.code.1.length := by rw [hlen_code]; exact j.isLt
  have hgate_eq : W.code.1.getD j.val (.con false, []) = (W.program.lines j).code := by
    rw [List.getD_eq_getElem _ _ hj_code, hcode_get j]
  rw [gateCheckCodeCut, hgate_eq, gateCheckB2]
  exact evalFullOp2_line_code (W.program.lines j) (evalCodeCut r W.code.1 cut env)
    (residualEvalB2 W Cut z y) fun a =>
      hwire _ fun d hd => hag d (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hd⟩)

/-- Compact variable re-indexing: input wire `w < r` maps to `w`, cut wire `r + c` (`c ∈ cut`)
maps to `r + cut.idxOf c`. -/
private def reindexWire (r : ℕ) (cut : List ℕ) (w : ℕ) : ℕ :=
  if w < r then w else r + cut.idxOf (w - r)

/-- Build the `K_chk + 1`-CNF template encoding `W(y) = target` using `cut.length` auxiliary cut
variables `r .. r + cut.length - 1`. -/
private def circuitCutCNF (K_dep K_chk : ℕ) (r : ℕ)
    (code : List ((fullSignature 2 Bool).Op × List ℕ) × List ℕ) (cut : List ℕ) (target : Bool) :
    CNF ℕ :=
  let tbl := (buildDepTable K_dep K_chk r code.1 cut).2
  let cutClauses : CNF ℕ := cut.flatMap fun c =>
    let S := cutGateDeps K_chk code.1 tbl c
    (BitString.enumList (min S.length K_chk)).map fun a =>
      let val := gateCheckCodeCut r code.1 cut (S.zip a) c
      (reindexWire r cut (r + c), val) ::
        (S.zip a).map fun p => (reindexWire r cut p.1, !p.2)
  let out := code.2.getD 0 0
  let S_out := tbl.getD out []
  let outClauses : CNF ℕ :=
    (BitString.enumList (min S_out.length K_dep)).flatMap fun a =>
      let val := (evalCodeCut r code.1 cut (S_out.zip a)).getD out false
      if val = target then []
      else [(S_out.zip a).map fun p => (reindexWire r cut p.1, !p.2)]
  cutClauses ++ outClauses

private theorem circuitCutCNF_width_and_vars (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (Cut : Finset (Fin W.size)) (hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut)
    (target : Bool) :
    (∀ cl ∈ circuitCutCNF K_dep K_chk r W.code cut target, cl.length ≤ K_chk + 1) ∧
    (∀ cl ∈ circuitCutCNF K_dep K_chk r W.code cut target, ∀ lit ∈ cl, lit.1 < r + cut.length) := by
  obtain ⟨_, hbd, _, _⟩ := buildDepTable_spec K_dep K_chk hK1 hK W cut Cut hcut_iff
  set tbl := (buildDepTable K_dep K_chk r W.code.1 cut).2
  have hreidx_lt : ∀ w, (w < r ∨ ∃ c ∈ cut, w = r + c) → reindexWire r cut w < r + cut.length := by
    intro w hw
    unfold reindexWire
    rcases hw with hwr | ⟨c, hc, rfl⟩
    · rw [ite_eq_left hwr]; omega
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have := List.idxOf_lt_length_of_mem hc
      omega
  have hS_lt (S : List ℕ) (hS : ∀ w ∈ S, w < r ∨ ∃ c ∈ cut, w = r + c) (a : List Bool) :
      ∀ lit ∈ (S.zip a).map fun p => (reindexWire r cut p.1, !p.2), lit.1 < r + cut.length := by
    intro lit hlit
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlit
    exact hreidx_lt p.1 (hS p.1 (List.of_mem_zip hp).1)
  have htbl_mem (w : ℕ) (u : ℕ) (hu : u ∈ tbl.getD w []) :
      u < r ∨ ∃ c ∈ cut, u = r + c := by
    by_cases hw : w < r + W.size
    · exact (hbd w hw).2 u hu |>.imp id fun ⟨c, hc, _, h⟩ => ⟨c, hc, h⟩
    · have hlen : tbl.length = r + W.size :=
        (buildDepTable_spec K_dep K_chk hK1 hK W cut Cut hcut_iff).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hu
      exact nomatch hu
  have hcut_deps_mem (c : ℕ) (u : ℕ) (hu : u ∈ cutGateDeps K_chk W.code.1 tbl c) :
      u < r ∨ ∃ c' ∈ cut, u = r + c' := by
    have hu' := dedupCap_subset K_chk _ hu
    simp only [List.mem_flatMap] at hu'
    obtain ⟨w, _, huw⟩ := hu'
    exact htbl_mem w u huw
  constructor
  · intro cl hcl
    simp only [circuitCutCNF, List.mem_append, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨c, _, a, ha, rfl⟩ | ⟨a, ha, hif⟩
    · have hzip_le : ((cutGateDeps K_chk W.code.1 tbl c).zip a).length ≤ K_chk := by
        rw [List.length_zip, BitString.mem_enumList.mp ha]
        omega
      change (((reindexWire r cut (r + c), _) ::
        ((cutGateDeps K_chk W.code.1 tbl c).zip a).map _).length) ≤ K_chk + 1
      simp only [List.length_cons, List.length_map]
      omega
    · split_ifs at hif with heq
      · exact nomatch hif
      · rw [List.mem_singleton] at hif
        subst hif
        rw [List.length_map, List.length_zip, BitString.mem_enumList.mp ha]
        omega
  · intro cl hcl lit hlit
    simp only [circuitCutCNF, List.mem_append, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨c, hc, a, _, rfl⟩ | ⟨a, _, hif⟩
    · rcases List.mem_cons.mp hlit with rfl | hlit'
      · exact hreidx_lt (r + c) (Or.inr ⟨c, hc, rfl⟩)
      · exact hS_lt _ (hcut_deps_mem c) a lit hlit'
    · split_ifs at hif with heq
      · exact nomatch hif
      · rw [List.mem_singleton] at hif
        subst hif
        exact hS_lt _ (htbl_mem _) a lit hlit

private theorem clause_eval_neg_zip_false (σ : ℕ → Bool) (f : ℕ → ℕ) (S : List ℕ) :
    Clause.eval σ ((S.zip (S.map (σ ∘ f))).map fun p => (f p.1, !p.2)) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨lit, hlit, hval⟩ := List.any_eq_true.mp h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlit
  obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
  have hiS : i < S.length := by
    simp only [List.length_zip, List.length_map, min_self] at hi; exact hi
  have hp1 : p.1 = S[i] := by simpa [List.getElem_zip] using congrArg Prod.fst hp_eq.symm
  have hp2 : p.2 = σ (f S[i]) := by simpa [List.getElem_zip] using congrArg Prod.snd hp_eq.symm
  simp only [Literal.eval, hp1, hp2, beq_iff_eq] at hval
  cases hσ : σ (f S[i]) <;> simp [hσ] at hval

private theorem clause_eval_neg_zip_true_of_ne (σ : ℕ → Bool) (f : ℕ → ℕ) (S : List ℕ)
    (a : List Bool) (ha : a.length = S.length) {i : ℕ} (hi : i < S.length)
    (hne : σ (f S[i]) ≠ a[i]'(ha ▸ hi)) :
    Clause.eval σ ((S.zip a).map fun p => (f p.1, !p.2)) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨(f S[i], !(a[i]'(ha ▸ hi))), ?_, ?_⟩
  · refine List.mem_map.mpr ⟨(S[i], a[i]'(ha ▸ hi)), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by rw [List.length_zip, ha, min_self]; exact hi, by simp⟩
  · cases h1 : σ (f S[i]) <;> cases h2 : a[i]'(ha ▸ hi) <;> simp_all

/-- **Exact semantic equivalence of `circuitCutCNF`**: when `buildDepTable` succeeds on a valid
duplicate-free cut `cut`, `W.eval I₂ y 0 = target` iff there is a cut assignment `z : Fin cut.length
→ Bool` satisfying `circuitCutCNF K_dep K_chk r W.code cut target` alongside `y`. -/
private theorem eval_eq_iff_exists_eval_circuitCutCNF (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep)
    (hK : K_dep ≤ K_chk) {r : ℕ} (W : Circuit (fullSignature 2 Bool) r 1) (cut : List ℕ)
    (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk r W.code.1 cut).1 = true)
    (y : BitString r) (target : Bool) :
    W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin cut.length → Bool,
        (circuitCutCNF K_dep K_chk r W.code cut target).eval
          (fun v => if hv : v < r then y ⟨v, hv⟩
            else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false) = true := by
  let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by simp [Cut]
  obtain ⟨htbl_len, hbd, _, hdom⟩ := buildDepTable_spec K_dep K_chk hK1 hK W cut Cut hcut_iff
  obtain ⟨hwire_dom, hchk_dom⟩ := hdom hok
  set tbl := (buildDepTable K_dep K_chk r W.code.1 cut).2
  have htbl_inr (w : ℕ) (k : Fin W.size) (hmem : r + k.val ∈ tbl.getD w []) : k ∈ Cut := by
    by_cases hw : w < r + W.size
    · rcases (hbd w hw).2 (r + k.val) hmem with hlt | ⟨c', hc', _, heq⟩
      · omega
      · have hk_eq : k.val = c' := by omega
        exact (hcut_iff k).mp (hk_eq ▸ hc')
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hmem
      exact nomatch hmem
  have hcomb_eval (z : Fin cut.length → Bool) :
      let σ : ℕ → Bool := fun v => if hv : v < r then y ⟨v, hv⟩
        else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false
      let zFull : Fin W.size → Bool := fun j =>
        if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false
      ∀ d : Fin r ⊕ Fin W.size, (match d with | .inl _ => True | .inr j => j ∈ Cut) →
        σ (reindexWire r cut (depWireToNat r d)) = Sum.elim y zFull d := by
    intro σ zFull d hd
    cases d with
    | inl i =>
      simp only [depWireToNat, reindexWire, i.isLt, ↓reduceIte, σ, ↓reduceDIte, Sum.elim_inl]
    | inr j =>
      have hj : j.val ∈ cut := (hcut_iff j).mpr hd
      have hidx : cut.idxOf j.val < cut.length := List.idxOf_lt_length_of_mem hj
      have hnot : ¬(r + j.val < r) := by omega
      have hnot2 : ¬(r + cut.idxOf j.val < r) := by omega
      simp only [depWireToNat, reindexWire, hnot, ↓reduceIte, Nat.add_sub_cancel_left, σ, hnot2,
        ↓reduceDIte, hidx, zFull, hj, Sum.elim_inr]
  have hout_eq : W.code.2.getD 0 0 = (W.outputs 0).toNat := by simp [Circuit.code]
  have hcnf_iff (z : Fin cut.length → Bool) :
      let σ : ℕ → Bool := fun v => if hv : v < r then y ⟨v, hv⟩
        else if hz : v - r < cut.length then z ⟨v - r, hz⟩ else false
      let zFull : Fin W.size → Bool := fun j =>
        if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false
      (circuitCutCNF K_dep K_chk r W.code cut target).eval σ = true ↔
        residualEvalB2 W Cut zFull y (W.outputs 0) = target ∧
        ∀ j ∈ Cut, gateCheckB2 W Cut zFull y j = zFull j := by
    intro σ zFull
    have hcomb := hcomb_eval z
    simp only [circuitCutCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_map_eq_true_iff, BitString.mem_enumList]
    have hcut_equiv :
        (∀ c ∈ cut, ∀ a : List Bool, a.length =
          min (cutGateDeps K_chk W.code.1 tbl c).length K_chk →
          Clause.eval σ ((reindexWire r cut (r + c),
            gateCheckCodeCut r W.code.1 cut ((cutGateDeps K_chk W.code.1 tbl c).zip a) c) ::
            ((cutGateDeps K_chk W.code.1 tbl c).zip a).map
              fun p => (reindexWire r cut p.1, !p.2)) = true) ↔
        ∀ j ∈ Cut, gateCheckB2 W Cut zFull y j = zFull j := by
      constructor
      · intro hall j hj
        have hj_cut : j.val ∈ cut := (hcut_iff j).mpr hj
        obtain ⟨hS_le, hS_mem⟩ := hchk_dom j hj
        set S := cutGateDeps K_chk W.code.1 tbl j.val
        let a : List Bool := S.map (σ ∘ reindexWire r cut)
        have ha_len : a.length = min S.length K_chk := by
          simp only [a, List.length_map, Nat.min_eq_left hS_le]
        have hcl := hall j.val hj_cut a ha_len
        rw [Clause.eval_cons, Bool.or_eq_true, Literal.eval_eq_true_iff,
          clause_eval_neg_zip_false σ (reindexWire r cut) S, Bool.false_eq_true, or_false] at hcl
        have hchk_eq : gateCheckCodeCut r W.code.1 cut (S.zip a) j.val =
            gateCheckB2 W Cut zFull y j := by
          refine (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y (S.zip a)).2.2 j
            fun d hd => ?_
          have hmemS : depWireToNat r d ∈ S := (hS_mem _).mpr ⟨d, hd, rfl⟩
          rw [lookupEnv_eq_of_forall_eq (f := σ ∘ reindexWire r cut) (by simp [a])
            (fun i hi => by simp [a]) hmemS]
          refine hcomb d ?_
          cases d with
          | inl _ => trivial
          | inr k =>
            have hS_sub := dedupCap_subset K_chk _ hmemS
            simp only [List.mem_flatMap] at hS_sub
            obtain ⟨w, _, huw⟩ := hS_sub
            exact htbl_inr w k huw
        have hhead : σ (reindexWire r cut (r + j.val)) = zFull j := hcomb (.inr j) hj
        rw [hchk_eq, hhead] at hcl
        exact hcl.symm
      · intro hcons c hc a ha
        let j : Fin W.size := ⟨c, hcut_lt c hc⟩
        have hj : j ∈ Cut := (hcut_iff j).mp hc
        obtain ⟨hS_le, hS_mem⟩ := hchk_dom j hj
        set S := cutGateDeps K_chk W.code.1 tbl c
        have ha_eq : a.length = S.length := by rwa [Nat.min_eq_left hS_le] at ha
        rw [Clause.eval_cons, Bool.or_eq_true, Literal.eval_eq_true_iff]
        by_cases hmatch : ∀ i (hi : i < S.length), σ (reindexWire r cut S[i]) = a[i]'(ha_eq ▸ hi)
        · left
          have hchk_eq : gateCheckCodeCut r W.code.1 cut (S.zip a) c =
              gateCheckB2 W Cut zFull y j := by
            refine (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y (S.zip a)).2.2 j
              fun d hd => ?_
            have hmemS : depWireToNat r d ∈ S := (hS_mem _).mpr ⟨d, hd, rfl⟩
            rw [lookupEnv_eq_of_forall_eq (f := σ ∘ reindexWire r cut) ha_eq.symm hmatch hmemS]
            refine hcomb d ?_
            cases d with
            | inl _ => trivial
            | inr k =>
              have hS_sub := dedupCap_subset K_chk _ hmemS
              simp only [List.mem_flatMap] at hS_sub
              obtain ⟨w, _, huw⟩ := hS_sub
              exact htbl_inr w k huw
          have hhead : σ (reindexWire r cut (r + c)) = zFull j := hcomb (.inr j) hj
          rw [hchk_eq, hhead, hcons j hj]
        · right
          push Not at hmatch
          obtain ⟨i, hi, hne⟩ := hmatch
          exact clause_eval_neg_zip_true_of_ne σ (reindexWire r cut) S a ha_eq hi hne
    have hout_equiv :
        (∀ a : List Bool, a.length = min (tbl.getD (W.code.2.getD 0 0) []).length K_dep →
          CNF.eval σ (if (evalCodeCut r W.code.1 cut ((tbl.getD (W.code.2.getD 0 0) []).zip a)).getD
              (W.code.2.getD 0 0) false = target then []
            else [((tbl.getD (W.code.2.getD 0 0) []).zip a).map
              fun p => (reindexWire r cut p.1, !p.2)]) = true) ↔
        residualEvalB2 W Cut zFull y (W.outputs 0) = target := by
      rw [hout_eq]
      set S_out := tbl.getD (W.outputs 0).toNat []
      have hout_lt : (W.outputs 0).toNat < r + W.size := Wire.toNat_lt (W.outputs 0)
      have hSout_le : S_out.length ≤ K_dep := (hbd _ hout_lt).1
      constructor
      · intro hall
        let a : List Bool := S_out.map (σ ∘ reindexWire r cut)
        have ha_len : a.length = min S_out.length K_dep := by
          simp only [a, List.length_map, Nat.min_eq_left hSout_le]
        have hcl := hall a ha_len
        have hev_eq : (evalCodeCut r W.code.1 cut (S_out.zip a)).getD (W.outputs 0).toNat false =
            residualEvalB2 W Cut zFull y (W.outputs 0) := by
          refine (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y (S_out.zip a)).2.1
            (W.outputs 0) fun d hd => ?_
          have hmemS : depWireToNat r d ∈ S_out := (hwire_dom (W.outputs 0) _).mpr ⟨d, hd, rfl⟩
          rw [lookupEnv_eq_of_forall_eq (f := σ ∘ reindexWire r cut) (by simp [a])
            (fun i hi => by simp [a]) hmemS]
          refine hcomb d ?_
          cases d with
          | inl _ => trivial
          | inr k => exact htbl_inr (W.outputs 0).toNat k hmemS
        rw [hev_eq] at hcl
        split_ifs at hcl with heq
        · exact heq
        · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true] at hcl
          have hfalse : Clause.eval σ ((S_out.zip a).map fun p => (reindexWire r cut p.1, !p.2)) =
              false := clause_eval_neg_zip_false σ (reindexWire r cut) S_out
          rw [hfalse] at hcl
          cases hcl
      · intro hres a ha
        have ha_eq : a.length = S_out.length := by rwa [Nat.min_eq_left hSout_le] at ha
        split_ifs with heq
        · rfl
        · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true]
          by_cases hmatch : ∀ i (hi : i < S_out.length),
              σ (reindexWire r cut S_out[i]) = a[i]'(ha_eq ▸ hi)
          · exfalso
            have hev_eq : (evalCodeCut r W.code.1 cut (S_out.zip a)).getD
              (W.outputs 0).toNat false =
                residualEvalB2 W Cut zFull y (W.outputs 0) := by
              refine (evalCodeCut_eq_residualEvalB2 W cut Cut hcut_iff zFull y (S_out.zip a)).2.1
                (W.outputs 0) fun d hd => ?_
              have hmemS : depWireToNat r d ∈ S_out := (hwire_dom (W.outputs 0) _).mpr ⟨d, hd, rfl⟩
              rw [lookupEnv_eq_of_forall_eq (f := σ ∘ reindexWire r cut) ha_eq.symm hmatch hmemS]
              refine hcomb d ?_
              cases d with
              | inl _ => trivial
              | inr k => exact htbl_inr (W.outputs 0).toNat k hmemS
            exact heq (hev_eq.trans hres)
          · push Not at hmatch
            obtain ⟨i, hi, hne⟩ := hmatch
            exact clause_eval_neg_zip_true_of_ne σ (reindexWire r cut) S_out a ha_eq hi hne
    rw [hcut_equiv, hout_equiv, and_comm]
  rw [eval_eq_iff_exists_cutAssign W Cut y target]
  constructor
  · rintro ⟨zFull, hout, hcons⟩
    let z : Fin cut.length → Bool :=
      fun i => zFull ⟨cut[i.val], hcut_lt _ (List.getElem_mem i.isLt)⟩
    refine ⟨z, (hcnf_iff z).mpr ?_⟩
    have hz_eq : ∀ j ∈ Cut,
        (if hj : j.val ∈ cut then z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false) =
          zFull j := by
      intro j hj
      have hj_cut : j.val ∈ cut := (hcut_iff j).mpr hj
      simp only [hj_cut, ↓reduceDIte, z]
      congr 1
      exact Fin.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem hj_cut))
    have hres_congr : ∀ w : Wire r W.size,
        residualEvalB2 W Cut (fun j => if hj : j.val ∈ cut then
          z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false) y w =
        residualEvalB2 W Cut zFull y w := by
      intro w
      cases w with
      | input i => rw [residualEvalB2_input, residualEvalB2_input]
      | gate j =>
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          by_cases hj : j ∈ Cut
          · rw [residualEvalB2_gate_of_mem W Cut _ y hj, residualEvalB2_gate_of_mem W Cut _ y hj,
              hz_eq j hj]
          · rw [residualEvalB2_gate_of_notMem W Cut _ y hj,
              residualEvalB2_gate_of_notMem W Cut _ y hj, gateCheckB2, gateCheckB2]
            refine congrArg (fullInterpretation (k := 2) (W.program.lines j).op) (funext fun a =>
              ?_)
            cases hwa : (W.program.lines j).wires a with
            | input i => rw [residualEvalB2_input, residualEvalB2_input]
            | gate j' => exact ih j' (W.program.lt_of_lines_wires_eq_gate j a j' hwa)
    refine ⟨(hres_congr (W.outputs 0)).trans hout, fun j hj => ?_⟩
    dsimp only
    rw [hz_eq j hj, gateCheckB2]
    have harg : (fun a => residualEvalB2 W Cut _ y ((W.program.lines j).wires a)) =
        (fun a => residualEvalB2 W Cut zFull y ((W.program.lines j).wires a)) :=
      funext fun a => hres_congr _
    rw [harg]
    exact hcons j hj
  · rintro ⟨z, hev⟩
    exact ⟨fun j => if hj : j.val ∈ cut then
        z ⟨cut.idxOf j.val, List.idxOf_lt_length_of_mem hj⟩ else false,
      (hcnf_iff z).mp hev⟩

/-! #### Polynomial-time certificates for `buildDepTable`, `evalCodeCut`, and `circuitCutCNF` -/

private abbrev FullGate := (fullSignature 2 Bool).Op × List ℕ
private abbrev FullCode := List FullGate × List ℕ

private abbrev encFullGate : FullGate ↪ List Bool := Circuit.encGate encFullOp2
private abbrev encFullCode : FullCode ↪ List Bool := Circuit.encCode encFullOp2

private theorem computableInPolyTime_buildDepTable (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × List ℕ => buildDepTable K_dep K_chk p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encFullGate)) (encList encNat))
      (encProd encBool (encList (encList encNat))) := by
  open ComputableInPolyTime in
  let In := (ℕ × List FullGate) × List ℕ
  let encIn := encProd (encProd encUnary (encList encFullGate)) (encList encNat)
  let Par := ℕ × List ℕ
  let encPar := encProd encUnary (encList encNat)
  let St := Bool × List (List ℕ)
  let encSt := encProd encBool (encList (encList encNat))
  let El := FullGate × ℕ
  let encEl := encProd encFullGate encUnary
  have hrIn : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (fst encUnary (encList encFullGate)).comp (fst _ _)
  have hgatesIn : ComputableInPolyTime (fun p : In => p.1.2) encIn (encList encFullGate) :=
    (snd encUnary (encList encFullGate)).comp (fst _ _)
  have hcutIn : ComputableInPolyTime (fun p : In => p.2) encIn (encList encNat) := snd _ _
  have hpar : ComputableInPolyTime (fun p : In => (p.1.1, p.2)) encIn encPar := hrIn.prod hcutIn
  have hlist : ComputableInPolyTime (fun p : In => p.1.2.zipIdx) encIn (encList encEl) :=
    (zipIdx encFullGate).comp hgatesIn
  have hinit : ComputableInPolyTime (fun p : In => (true, (List.range p.1.1).map fun i => [i]))
      encIn encSt :=
    (const true).prod
      ((map (unary_to_binary.cons' (const []))).comp (range.comp hrIn))
  let StepIn := (Par × St) × El
  let encStep := encProd (encProd encPar encSt) encEl
  have hstep : ComputableInPolyTime
      (fun q : StepIn => depTableStep K_dep K_chk q.1.1 q.1.2 q.2) encStep encSt := by
    have hps := fst (encProd encPar encSt) encEl
    have hel := snd (encProd encPar encSt) encEl
    have hrS : ComputableInPolyTime (fun q : StepIn => (Prod.fst q).1.1) encStep encUnary :=
      (fst encUnary (encList encNat)).comp ((fst encPar encSt).comp hps)
    have hcutS : ComputableInPolyTime (fun q : StepIn =>
      (Prod.fst q).1.2) encStep (encList encNat) :=
      (snd encUnary (encList encNat)).comp ((fst encPar encSt).comp hps)
    have hokS : ComputableInPolyTime (fun q : StepIn => (Prod.fst q).2.1) encStep encBool :=
      (fst encBool (encList (encList encNat))).comp ((snd encPar encSt).comp hps)
    have htblS : ComputableInPolyTime (fun q : StepIn => (Prod.fst q).2.2) encStep
        (encList (encList encNat)) :=
      (snd encBool (encList (encList encNat))).comp ((snd encPar encSt).comp hps)
    have hargsS : ComputableInPolyTime (fun q : StepIn =>
      (Prod.snd q).1.2) encStep (encList encNat) :=
      (snd encFullOp2 (encList encNat)).comp ((fst encFullGate encUnary).comp hel)
    have hgS : ComputableInPolyTime (fun q : StepIn => (Prod.snd q).2) encStep encUnary :=
      (snd encFullGate encUnary).comp hel
    have htake2 : ComputableInPolyTime (fun q : StepIn => (Prod.snd q).1.2.take 2) encStep
        (encList encNat) := listTakeWithInput hargsS (const 2)
    have hraw : ComputableInPolyTime
        (fun q : StepIn => ((Prod.snd q).1.2.take 2).flatMap fun w => (Prod.fst q).2.2.getD w [])
        encStep (encList encNat) :=
      flatMapWithInput htake2
        (listGetD_binary [] (htblS.comp (fst encStep encNat)) (snd encStep encNat))
    have hchild : ComputableInPolyTime
        (fun q : StepIn => dedupCap K_chk (((Prod.snd q).1.2.take 2).flatMap fun w =>
          (Prod.fst q).2.2.getD w [])) encStep (encList encNat) :=
      (computableInPolyTime_dedupCap K_chk).comp hraw
    have hclen := (length encNat).comp hchild
    have hleChk := unary_le' hclen (const K_chk)
    have hleDep := unary_le' hclen (const K_dep)
    have hgBin := unary_to_binary.comp hgS
    have hinCut := decide_mem hcutS hgBin
    have hrgBin := unary_to_binary.comp (unary_add' hrS hgS)
    have hbrCut := (bool_and' hokS hleChk).prod
      (listAppend' htblS ((hrgBin.cons' (const [])).cons' (const [])))
    have hbrNo := (bool_and' hokS hleDep).prod
      (listAppend' htblS ((hleDep.ite hchild (const [])).cons' (const [])))
    exact (hinCut.ite hbrCut hbrNo).of_enc_eq fun ⟨⟨⟨r, cut⟩, ⟨ok, tbl⟩⟩, ⟨gate, g⟩⟩ =>
      congrArg encSt (by simp only [depTableStep, decide_eq_true_eq, Function.comp_apply])
  let M : ℕ := max 1 K_dep
  have hfold := foldlWith_spec (encIn := encIn) (encP := encPar) (encB := encSt) (encA := encEl)
    (encL := encList encEl) hpar hlist hinit hstep
    (invariant := fun p consumed st =>
      st.2.length = p.1.1 + consumed.length ∧
      ∀ d ∈ st.2, d.length ≤ M ∧ ∀ u ∈ d, u ≤ p.1.1 + p.1.2.length)
    (fun p => ⟨by simp, fun d hd => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      have hi' := List.mem_range.mp hi
      exact ⟨by simp [M], fun u hu => by rw [List.mem_singleton] at hu; omega⟩⟩)
    (fun p consumed st el hpre ⟨hL, hbd⟩ => by
      have hel_mem : el ∈ p.1.2.zipIdx :=
        hpre.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have hel_snd : el.2 < p.1.2.length := by
        obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hel_mem
        rw [List.length_zipIdx] at hk
        have : el.2 = k := by simpa [List.getElem_zipIdx] using congrArg Prod.snd heq.symm
        omega
      dsimp only [depTableStep]
      have hraw_bd : ∀ u ∈ ((el.1.2.take 2).flatMap fun w => st.2.getD w []),
          u ≤ p.1.1 + p.1.2.length := by
        intro u hu
        rw [List.mem_flatMap] at hu
        obtain ⟨w, _, huw⟩ := hu
        by_cases hw : w < st.2.length
        · rw [List.getD_eq_getElem _ _ hw] at huw
          exact (hbd _ (List.getElem_mem hw)).2 u huw
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at huw
          exact nomatch huw
      split_ifs with h1 h2
      · refine ⟨by simp [hL]; omega, fun d hd => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hbd d hd
        · exact ⟨by simp [M], fun u hu => by rw [List.mem_singleton] at hu; omega⟩
      · refine ⟨by simp [hL]; omega, fun d hd => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hbd d hd
        · exact ⟨h2.trans (le_max_right 1 K_dep),
          fun u hu => hraw_bd u (dedupCap_subset K_chk _ hu)⟩
      · refine ⟨by simp [hL]; omega, fun d hd => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact hbd d hd
        · exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩)
    (size := fun p => 3 + ((encIn p).length + 1) * (2 * (M * (2 * ((encIn p).length + 1) + 1)) + 1))
    (by
      refine PolyBounded.of_forall_le (8 * M + 8) 2 fun p => ?_
      set N := (encIn p).length
      have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have h2 : (N + 1) * (2 * (M * (2 * (N + 1) + 1)) + 1) ≤ (6 * M + 1) * (N + 1) ^ 2 := by
        have hsq : (N + 1) ≤ (N + 1) ^ 2 := Nat.le_self_pow (by decide) _
        have heq : (N + 1) * (2 * (M * (2 * (N + 1) + 1)) + 1) =
            4 * M * (N + 1) ^ 2 + (2 * M + 1) * (N + 1) := by ring
        rw [heq]
        nlinarith [Nat.mul_le_mul_left (2 * M + 1) hsq]
      nlinarith)
    (fun p consumed st hpre ⟨hL, hbd⟩ => by
      have hrg_le : p.1.1 + p.1.2.length ≤ (encIn p).length := by
        have h1 : (encProd encUnary (encList encFullGate) p.1).length ≤ (encIn p).length :=
          length_le_encProd_left (encProd encUnary (encList encFullGate)) (encList encNat) p
        have h2 : (encProd encUnary (encList encFullGate) p.1).length =
            2 * p.1.1 + 1 + (encList encFullGate p.1.2).length := by
          simp only [length_encProd, encUnary_apply, List.length_replicate]
        have h3 : p.1.2.length ≤ (encList encFullGate p.1.2).length :=
          length_le_length_encList encFullGate p.1.2
        omega
      have hcons_le : consumed.length ≤ p.1.2.length := by
        have := hpre.length_le; simpa [List.length_zipIdx] using this
      have hst_len : st.2.length ≤ (encIn p).length + 1 := by omega
      have hnat_bd (u : ℕ) (hu : u ≤ p.1.1 + p.1.2.length) :
          (encNat u).length ≤ (encIn p).length + 1 := by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_self u).trans (by omega)
      have hed : ∀ d ∈ st.2, (encList encNat d).length ≤ M * (2 * ((encIn p).length + 1) + 1) := by
        intro d hd
        obtain ⟨hdL, hdu⟩ := hbd d hd
        exact (length_encList_le encNat d (b := (encIn p).length + 1)
          fun u hu => hnat_bd u (hdu u hu)).trans (Nat.mul_le_mul_right _ hdL)
      have hlist_bd := (length_encList_le (encList encNat) st.2
        (b := M * (2 * ((encIn p).length + 1) + 1)) hed).trans (Nat.mul_le_mul_right _ hst_len)
      rw [length_encProd]
      simp only [encBool_apply, List.length_singleton]
      omega)
  exact hfold.1

private theorem computableInPolyTime_lookupEnv :
    ComputableInPolyTime (fun p : List (ℕ × Bool) × ℕ => lookupEnv p.1 p.2)
      (encProd (encList (encProd encNat encBool)) encNat) encBool := by
  open ComputableInPolyTime in
  let encIn := encProd (encList (encProd encNat encBool)) encNat
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × Bool) × (ℕ × Bool) => if q.2.1 = q.1.1 then q.2.2 else q.1.2)
      (encProd (encProd encNat encBool) (encProd encNat encBool)) encBool := by
    have h1 := fst (encProd encNat encBool) (encProd encNat encBool)
    have h2 := snd (encProd encNat encBool) (encProd encNat encBool)
    have heq := decide_eq' ((fst encNat encBool).comp h2) ((fst encNat encBool).comp h1)
    exact (heq.ite ((snd encNat encBool).comp h2) ((snd encNat encBool).comp h1)).of_enc_eq
      fun _ => congrArg encBool (by simp [decide_eq_true_eq])
  exact (foldlWith_spec (encIn := encIn) (encP := encNat) (encB := encBool)
    (encA := encProd encNat encBool) (encL := encList (encProd encNat encBool))
    (step := fun (w : ℕ) (acc : Bool) (p : ℕ × Bool) => if p.1 = w then p.2 else acc)
    (snd _ _) (fst _ _) (const false) hstep
    (invariant := fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (size := fun _ => 1) (PolyBounded.const 1)
    (fun _ _ _ _ _ => by simp [encBool_apply])).1

private theorem computableInPolyTime_evalFullOp2 :
    ComputableInPolyTime (fun p : (fullSignature 2 Bool).Op × (Bool × Bool) =>
        evalFullOp2 p.1 p.2.1 p.2.2)
      (encProd encFullOp2 (encProd encBool encBool)) encBool := by
  let _ : Finite (fullSignature 2 Bool).Op := instFiniteFullOp2Bool
  exact ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_evalCodeCut :
    ComputableInPolyTime
      (fun p : (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool)) =>
        evalCodeCut p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary (encList encFullGate))
        (encProd (encList encNat) (encList (encProd encNat encBool))))
      (encList encBool) := by
  open ComputableInPolyTime in
  let In := (ℕ × List FullGate) × (List ℕ × List (ℕ × Bool))
  let encIn := encProd (encProd encUnary (encList encFullGate))
    (encProd (encList encNat) (encList (encProd encNat encBool)))
  let Par := ℕ × List ℕ × List (ℕ × Bool)
  let encPar := encProd encUnary (encProd (encList encNat) (encList (encProd encNat encBool)))
  let El := FullGate × ℕ
  let encEl := encProd encFullGate encUnary
  have hrIn : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (fst encUnary (encList encFullGate)).comp (fst _ _)
  have hgatesIn : ComputableInPolyTime (fun p : In => p.1.2) encIn (encList encFullGate) :=
    (snd encUnary (encList encFullGate)).comp (fst _ _)
  have hcutIn : ComputableInPolyTime (fun p : In => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) _).comp (snd _ _)
  have henvIn : ComputableInPolyTime (fun p : In =>
    p.2.2) encIn (encList (encProd encNat encBool)) :=
    (snd (encList encNat) _).comp (snd _ _)
  have hpar : ComputableInPolyTime (fun p : In => (p.1.1, p.2.1, p.2.2)) encIn encPar :=
    hrIn.prod (hcutIn.prod henvIn)
  have hlist : ComputableInPolyTime (fun p : In => p.1.2.zipIdx) encIn (encList encEl) :=
    (zipIdx encFullGate).comp hgatesIn
  have hinit : ComputableInPolyTime
      (fun p : In => (List.range p.1.1).map (lookupEnv p.2.2)) encIn (encList encBool) :=
    mapWithInput (range.comp hrIn)
      (computableInPolyTime_lookupEnv.comp
        ((henvIn.comp (fst encIn encUnary)).prod (unary_to_binary.comp (snd encIn encUnary))))
  let StepIn := (Par × List Bool) × El
  let encStep := encProd (encProd encPar (encList encBool)) encEl
  have hstep : ComputableInPolyTime
      (fun q : StepIn => evalCodeCutStep q.1.1 q.1.2 q.2) encStep (encList encBool) := by
    have hps := fst (encProd encPar (encList encBool)) encEl
    have hel := snd (encProd encPar (encList encBool)) encEl
    have hp := (fst encPar (encList encBool)).comp hps
    have hvals := (snd encPar (encList encBool)).comp hps
    have hrS := (fst encUnary _).comp hp
    have hce := (snd encUnary _).comp hp
    have hcutS := (fst (encList encNat) _).comp hce
    have henvS := (snd (encList encNat) _).comp hce
    have hgateS := (fst encFullGate encUnary).comp hel
    have hgS := (snd encFullGate encUnary).comp hel
    have hopS := (fst encFullOp2 (encList encNat)).comp hgateS
    have hargsS := (snd encFullOp2 (encList encNat)).comp hgateS
    have ha0 := listGetD_binary (encA := encBool) false hvals (listGetD_binary 0 hargsS (const 0))
    have ha1 := listGetD_binary (encA := encBool) false hvals (listGetD_binary 0 hargsS (const 1))
    have hgv := computableInPolyTime_evalFullOp2.comp (hopS.prod (ha0.prod ha1))
    have hinCut := decide_mem hcutS (unary_to_binary.comp hgS)
    have hlk := computableInPolyTime_lookupEnv.comp
      (henvS.prod (unary_to_binary.comp (unary_add' hrS hgS)))
    exact (listAppend' hvals ((hinCut.ite hlk hgv).cons' (const []))).of_enc_eq
      fun ⟨⟨⟨r, cut, env⟩, vals⟩, ⟨gate, g⟩⟩ =>
      congrArg (encList encBool) (by simp only [evalCodeCutStep, decide_eq_true_eq,
        Function.comp_apply])
  exact (foldlWith_spec (encIn := encIn) (encP := encPar) (encB := encList encBool) (encA := encEl)
    (encL := encList encEl) hpar hlist hinit hstep
    (invariant := fun p consumed vals => vals.length = p.1.1 + consumed.length)
    (fun p => by simp)
    (fun _ _ _ _ _ hL => by simp [evalCodeCutStep, hL]; omega)
    (size := fun p => 3 * ((encIn p).length + 1))
    (PolyBounded.of_forall_le 3 1 fun p => by rw [pow_one])
    (fun p consumed vals hpre hL => by
      have h1 : (encProd encUnary (encList encFullGate) p.1).length ≤ (encIn p).length :=
        length_le_encProd_left (encProd encUnary (encList encFullGate)) _ p
      have h2 : (encProd encUnary (encList encFullGate) p.1).length =
          2 * p.1.1 + 1 + (encList encFullGate p.1.2).length := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h3 : p.1.2.length ≤ (encList encFullGate p.1.2).length :=
        length_le_length_encList encFullGate p.1.2
      have h4 : consumed.length ≤ p.1.2.length := by
        have := hpre.length_le; simpa [List.length_zipIdx] using this
      have hbd := length_encList_le encBool vals (b := 1) fun _ _ => by simp [encBool_apply]
      omega)).1

private theorem computableInPolyTime_circuitCutCNF (K_dep K_chk : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × FullCode) × (List ℕ × Bool) =>
        circuitCutCNF K_dep K_chk p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encFullCode) (encProd (encList encNat) encBool)) encCNF := by
  open ComputableInPolyTime in
  let In := (ℕ × FullCode) × (List ℕ × Bool)
  let encIn := encProd (encProd encUnary encFullCode) (encProd (encList encNat) encBool)
  have hrIn : ComputableInPolyTime (fun p : In => p.1.1) encIn encUnary :=
    (fst encUnary encFullCode).comp (fst _ _)
  have hcodeIn : ComputableInPolyTime (fun p : In => p.1.2) encIn encFullCode :=
    (snd encUnary encFullCode).comp (fst _ _)
  have hgatesIn : ComputableInPolyTime (fun p : In => p.1.2.1) encIn (encList encFullGate) :=
    (fst (encList encFullGate) (encList encNat)).comp hcodeIn
  have houtsIn : ComputableInPolyTime (fun p : In => p.1.2.2) encIn (encList encNat) :=
    (snd (encList encFullGate) (encList encNat)).comp hcodeIn
  have hcutIn : ComputableInPolyTime (fun p : In => p.2.1) encIn (encList encNat) :=
    (fst (encList encNat) encBool).comp (snd _ _)
  have htgtIn : ComputableInPolyTime (fun p : In => p.2.2) encIn encBool :=
    (snd (encList encNat) encBool).comp (snd _ _)
  have htblIn : ComputableInPolyTime
      (fun p : In => (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2)
      encIn (encList (encList encNat)) :=
    (snd encBool _).comp ((computableInPolyTime_buildDepTable K_dep K_chk).comp
      ((hrIn.prod hgatesIn).prod hcutIn))
  have hreidx : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × ℕ => reindexWire q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) encNat) encNat := by
    have hrc := fst (encProd encUnary (encList encNat)) encNat
    have hw := snd (encProd encUnary (encList encNat)) encNat
    have hr := (fst encUnary (encList encNat)).comp hrc
    have hcut := (snd encUnary (encList encNat)).comp hrc
    have hrBin := unary_to_binary.comp hr
    have hlt := binary_lt' hw hrBin
    have hsub := binary_sub' hw hrBin
    have hidx := idxOfWithInput hcut hsub
    exact (hlt.ite hw (unary_to_binary.comp (unary_add' hr hidx))).of_enc_eq fun q =>
      congrArg encNat (by simp only [reindexWire, decide_eq_true_eq, Function.comp_apply])
  -- Helper: `(In, S, a) ↦ (S.zip a).map fun u => (reindexWire r cut u.1, !u.2)`
  have hclauseBody : ComputableInPolyTime
      (fun q : (In × List ℕ) × List Bool =>
        (q.1.2.zip q.2).map fun u => (reindexWire q.1.1.1.1 q.1.1.2.1 u.1, !u.2))
      (encProd (encProd encIn (encList encNat)) encBits) (encList (encProd encNat encBool)) := by
    let Q := (In × List ℕ) × List Bool
    let encQ := encProd (encProd encIn (encList encNat)) encBits
    have hq1 := fst (encProd encIn (encList encNat)) encBits
    have haQ := snd (encProd encIn (encList encNat)) encBits
    have hinQ := (fst encIn (encList encNat)).comp hq1
    have hSQ := (snd encIn (encList encNat)).comp hq1
    have hzipQ : ComputableInPolyTime (fun q : Q => q.1.2.zip q.2) encQ
        (encList (encProd encNat encBool)) :=
      (zip encNat encBool).comp (hSQ.prod (bitsToList.comp haQ))
    have hrcQ := (hrIn.comp hinQ).prod (hcutIn.comp hinQ)
    exact mapWithInput hzipQ
      ((hreidx.comp ((hrcQ.comp (fst encQ _)).prod ((fst encNat encBool).comp (snd encQ _)))).prod
        (bool_not.comp ((snd encNat encBool).comp (snd encQ _))))
  -- 1. Cut clauses
  have hcutClauses : ComputableInPolyTime
      (fun p : In => p.2.1.flatMap fun c =>
        let S := cutGateDeps K_chk p.1.2.1 (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2 c
        (BitString.enumList (min S.length K_chk)).map fun a =>
          let val := gateCheckCodeCut p.1.1 p.1.2.1 p.2.1 (S.zip a) c
          (reindexWire p.1.1 p.2.1 (p.1.1 + c), val) ::
            (S.zip a).map fun u => (reindexWire p.1.1 p.2.1 u.1, !u.2))
      encIn encCNF := by
    let P1 := In × ℕ
    let encP1 := encProd encIn encNat
    have hin1 := fst encIn encNat
    have hc1 := snd encIn encNat
    have hgate1 := listGetD_binary (encA := encFullGate) (.con false, []) (hgatesIn.comp hin1) hc1
    have htake2 := listTakeWithInput ((snd encFullOp2 (encList encNat)).comp hgate1) (const 2)
    have hraw1 : ComputableInPolyTime
        (fun q : P1 => (((q.1.1.2.1.getD q.2 (.con false, [])).2.take 2).flatMap fun w =>
          (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD w []))
        encP1 (encList encNat) :=
      flatMapWithInput htake2
        (listGetD_binary [] ((htblIn.comp hin1).comp (fst encP1 encNat)) (snd encP1 encNat))
    have hS1 : ComputableInPolyTime
        (fun q : P1 => cutGateDeps K_chk q.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2 q.2)
        encP1 (encList encNat) := (computableInPolyTime_dedupCap K_chk).comp hraw1
    have hmin1 : ComputableInPolyTime
        (fun q : P1 => min (cutGateDeps K_chk q.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2 q.2).length K_chk)
        encP1 encUnary := by
      have hl := (length encNat).comp hS1
      exact ((unary_le' hl (const K_chk)).ite hl (const K_chk)).of_enc_eq fun q =>
        congrArg encUnary (by simp only [decide_eq_true_eq,
          Function.comp_apply]; split_ifs with h <;> omega)
    have henum1 : ComputableInPolyTime
        (fun q : P1 => BitString.enumList (min (cutGateDeps K_chk q.1.1.2.1
          (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2 q.2).length K_chk))
        encP1 (encList encBits) :=
      bitsEnumList_of_polyBounded hmin1
        (PolyBounded.of_forall_le (2 ^ K_chk) 0 fun q => by
          rw [pow_zero, mul_one]
          exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.min_le_right _ _))
    let P2 := P1 × List Bool
    let encP2 := encProd encP1 encBits
    have hp1_2 := fst encP1 encBits
    have ha2 := snd encP1 encBits
    have hin2 := hin1.comp hp1_2
    have hc2 := hc1.comp hp1_2
    have hS2 := hS1.comp hp1_2
    have henv2 := (zip encNat encBool).comp (hS2.prod (bitsToList.comp ha2))
    have hvals2 := computableInPolyTime_evalCodeCut.comp
      (((hrIn.comp hin2).prod (hgatesIn.comp hin2)).prod ((hcutIn.comp hin2).prod henv2))
    have hgate2 := hgate1.comp hp1_2
    have hop2 := (fst encFullOp2 (encList encNat)).comp hgate2
    have hargs2 := (snd encFullOp2 (encList encNat)).comp hgate2
    have hval2 : ComputableInPolyTime
        (fun q : P2 => gateCheckCodeCut q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1
          ((cutGateDeps K_chk q.1.1.1.2.1
            (buildDepTable K_dep K_chk q.1.1.1.1 q.1.1.1.2.1 q.1.1.2.1).2 q.1.2).zip q.2) q.1.2)
        encP2 encBool :=
      computableInPolyTime_evalFullOp2.comp
        (hop2.prod
          ((listGetD_binary (encA :=
            encBool) false hvals2 (listGetD_binary 0 hargs2 (const 0))).prod
            (listGetD_binary (encA := encBool) false hvals2 (listGetD_binary 0 hargs2 (const 1)))))
    have hheadVar := hreidx.comp
      (((hrIn.comp hin2).prod (hcutIn.comp hin2)).prod
        (binary_add' (unary_to_binary.comp (hrIn.comp hin2)) hc2))
    have htail2 := hclauseBody.comp ((hin2.prod hS2).prod ha2)
    have hcl2 := (hheadVar.prod hval2).cons' htail2
    exact (flatMapWithInput hcutIn (mapWithInput henum1 hcl2)).of_enc_eq fun _ => rfl
  -- 2. Output clauses
  have houtClauses : ComputableInPolyTime
      (fun p : In =>
        let out := p.1.2.2.getD 0 0
        let S_out := (buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD out []
        (BitString.enumList (min S_out.length K_dep)).flatMap fun a =>
          let val := (evalCodeCut p.1.1 p.1.2.1 p.2.1 (S_out.zip a)).getD out false
          if val = p.2.2 then []
          else [(S_out.zip a).map fun u => (reindexWire p.1.1 p.2.1 u.1, !u.2)])
      encIn encCNF := by
    have houtIn := listGetD_binary (encA := encNat) 0 houtsIn (const 0)
    have hSoutIn := listGetD_binary (encA := encList encNat) [] htblIn houtIn
    have hminO : ComputableInPolyTime
        (fun p : In => min ((buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD
          (p.1.2.2.getD 0 0) []).length K_dep) encIn encUnary := by
      have hl := (length encNat).comp hSoutIn
      exact ((unary_le' hl (const K_dep)).ite hl (const K_dep)).of_enc_eq fun p =>
        congrArg encUnary (by simp only [decide_eq_true_eq,
          Function.comp_apply]; split_ifs with h <;> omega)
    have henumO : ComputableInPolyTime
        (fun p : In =>
          BitString.enumList (min ((buildDepTable K_dep K_chk p.1.1 p.1.2.1 p.2.1).2.getD
          (p.1.2.2.getD 0 0) []).length K_dep)) encIn (encList encBits) :=
      bitsEnumList_of_polyBounded hminO
        (PolyBounded.of_forall_le (2 ^ K_dep) 0 fun p => by
          rw [pow_zero, mul_one]
          exact Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.min_le_right _ _))
    let P3 := In × List Bool
    let encP3 := encProd encIn encBits
    have hin3 := fst encIn encBits
    have ha3 := snd encIn encBits
    have hout3 := houtIn.comp hin3
    have hSout3 := hSoutIn.comp hin3
    have henv3 := (zip encNat encBool).comp (hSout3.prod (bitsToList.comp ha3))
    have hvals3 := computableInPolyTime_evalCodeCut.comp
      (((hrIn.comp hin3).prod (hgatesIn.comp hin3)).prod ((hcutIn.comp hin3).prod henv3))
    have hval3 := listGetD_binary (encA := encBool) false hvals3 hout3
    have heq3 := decide_eq' hval3 (htgtIn.comp hin3)
    have hcl3 := hclauseBody.comp ((hin3.prod hSout3).prod ha3)
    have hbody3 : ComputableInPolyTime
        (fun q : P3 =>
          let out := q.1.1.2.2.getD 0 0
          let S_out := (buildDepTable K_dep K_chk q.1.1.1 q.1.1.2.1 q.1.2.1).2.getD out []
          if (evalCodeCut q.1.1.1 q.1.1.2.1 q.1.2.1 (S_out.zip q.2)).getD out false =
            q.1.2.2 then []
          else [(S_out.zip q.2).map fun u => (reindexWire q.1.1.1 q.1.2.1 u.1, !u.2)])
        encP3 encCNF :=
      (heq3.ite (const []) (hcl3.cons' (const []))).of_enc_eq fun q =>
        congrArg encCNF (by dsimp only [Function.comp_apply]; simp only [decide_eq_true_eq])
    exact (flatMapWithInput henumO hbody3).of_enc_eq fun _ => rfl
  exact (listAppend' hcutClauses houtClauses).of_enc_eq fun _ => rfl


/-! ### Part A: Bit-packed variable numbering on `CookLevin.Quasilinear.Layout` -/

private structure PackedSpec where
  k : ℕ
  S : ℕ
  κ : ℕ
  D : MachineData
  fits : ∀ n, D.Fits (Layout.mk k S (n + κ))

private def PackedSpec.layout (spec : PackedSpec) (x : List Bool) : Layout :=
  Layout.mk spec.k spec.S (x.length + spec.κ)

private theorem layout_L_pos (Λ : Layout) : 0 < Λ.L := by
  change 0 < (schedule (Λ.κ + 1)).length
  rw [schedule, List.length_append, List.length_map, List.length_reverse, List.length_range]
  omega

private theorem layout_RB_pos (Λ : Layout) : 0 < Λ.RB := by
  unfold Layout.RB Layout.C; omega

private theorem layout_P_pos (Λ : Layout) : 0 < Λ.P := by
  unfold Layout.P Layout.W Layout.τ; omega

private theorem layout_A_pos (Λ : Layout) (R : ℕ) : 0 < Λ.A R := by
  unfold Layout.A; omega

private theorem layout_N_pos (Λ : Layout) : 0 < Λ.N := by
  have := Λ.two_le_N; omega

private theorem layout_MAXI_pos (Λ : Layout) : 0 < Λ.MAXI := by
  have := Λ.two_le_N; unfold Layout.MAXI; nlinarith

/-- Polynomial upper bound on the high metadata field of `packVar`. -/
private def packedHighBound (Λ : Layout) (R : ℕ) : ℕ :=
  8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R + 2)

/-- Bit width `r = τ + ⌈log₂ (packedHighBound Λ R)⌉` of packed variables. -/
private def packedWidthR (Λ : Layout) (R : ℕ) : ℕ :=
  Λ.τ + Nat.clog 2 (packedHighBound Λ R)

private theorem packedHighBound_pos (Λ : Layout) (R : ℕ) : 0 < packedHighBound Λ R := by
  unfold packedHighBound; omega

private theorem packedWidthR_le_variableBits_add (Λ : Layout) (R : ℕ) :
    packedWidthR Λ R ≤ Λ.variableBits R + 5 := by
  have hN_pos := layout_N_pos Λ
  have hN_RB : Λ.N * Λ.RB ≤ Λ.AUX := by
    unfold Layout.AUX Layout.inner; omega
  have hN_kLP : Λ.N * (Λ.k * Λ.L * Λ.P) ≤ Λ.AUX := by
    have h1 : Λ.k * Λ.L * Λ.N * Λ.P ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_succ _)
    have heq : Λ.N * (Λ.k * Λ.L * Λ.P) = Λ.k * Λ.L * Λ.N * Λ.P := by ring
    unfold Layout.AUX Layout.inner
    omega
  have hN_2 : Λ.N * 2 ≤ Λ.AUX := by
    have h1 : Λ.N ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) := by
      calc Λ.N = 1 * Λ.N * 1 := by ring
        _ ≤ (Λ.k * Λ.L + 1) * Λ.N * (Λ.P + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
    unfold Layout.AUX Layout.inner
    omega
  have hN_aux : Λ.N * (7 * (Λ.k + 1) * Λ.A R) = 7 * Λ.MAXI * Λ.A R := by
    unfold Layout.MAXI; ring
  have hmul : Λ.N * packedHighBound Λ R ≤ 24 * (Λ.AUX + 7 * Λ.MAXI * Λ.A R) := by
    unfold packedHighBound
    have hexp : Λ.N * (8 * (Λ.RB + Λ.k * Λ.L * Λ.P + 7 * (Λ.k + 1) * Λ.A R + 2)) =
        8 * (Λ.N * Λ.RB + Λ.N * (Λ.k * Λ.L * Λ.P) + Λ.N * (7 * (Λ.k + 1) * Λ.A R) +
          Λ.N * 2) := by ring
    rw [hexp, hN_aux]
    omega
  have hvb := Λ.lt_two_pow_variableBits R
  have hclog := Nat.pow_clog_lt_mul (b := 2) (n := packedHighBound Λ R) one_lt_two
    (Nat.ne_of_gt (packedHighBound_pos Λ R))
  have hpow : 2 ^ packedWidthR Λ R < 2 ^ (Λ.variableBits R + 6) := by
    unfold packedWidthR
    rw [pow_add]
    change Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < 2 ^ (Λ.variableBits R + 6)
    have h1 : Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R) < Λ.N * (2 * packedHighBound Λ R) :=
      Nat.mul_lt_mul_of_pos_left hclog hN_pos
    have h2 : Λ.N * (2 * packedHighBound Λ R) = 2 * (Λ.N * packedHighBound Λ R) := by ring
    have h3 : 2 ^ (Λ.variableBits R + 6) = 64 * 2 ^ Λ.variableBits R := by
      rw [pow_add]; ring
    omega
  have hlt := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow
  omega

/-- Bit-packed variable numbering: puts the `τ`-bit time/wire index in the low `τ` bits (`% Λ.N`)
and a `poly(τ)`-bounded metadata tag in the high bits (`/ Λ.N`). -/
private def packVar (Λ : Layout) (R : ℕ) (v : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  if v < Λ.AUX then
    let m := v % 8
    let q := v / 8
    if m = 0 then 0
    else if m = 1 then N * 8
    else if m = 2 then q / Λ.RB + N * (1 + 8 * (q % Λ.RB))
    else if m = 3 then (q / Λ.P) % N + N * (2 + 8 * ((q / Λ.P / N) * Λ.P + q % Λ.P))
    else if m = 4 then q % N + N * (3 + 8 * (q / N))
    else 0
  else
    let r := v - Λ.AUX
    let i := r % A
    let q := r / A
    let famIdx := q / M
    let inst := q % M
    if famIdx = 5 then
      (inst / k') % N + N * (4 + 8 * ((5 * k' + inst % k') * A + i))
    else
      inst % N + N * (5 + 8 * ((famIdx * (Λ.k + 1) + inst / N) * A + i))

/-- Left inverse of `packVar` on valid layout variables. -/
private def unpackVar (Λ : Layout) (R : ℕ) (u : ℕ) : ℕ :=
  let N := Λ.N
  let A := Λ.A R
  let M := Λ.MAXI
  let k' := max Λ.k 1
  let low := u % N
  let high := u / N
  let tag := high % 8
  let p := high / 8
  if tag = 0 then p
  else if tag = 1 then 2 + 8 * (low * Λ.RB + p)
  else if tag = 2 then 3 + 8 * (((p / Λ.P) * N + low) * Λ.P + p % Λ.P)
  else if tag = 3 then 4 + 8 * (p * N + low)
  else if tag = 4 then
    let i := p % A
    let q' := p / A
    let j := q' % k'
    let famIdx := q' / k'
    Λ.AUX + (famIdx * M + (low * k' + j)) * A + i
  else
    let i := p % A
    let q' := p / A
    let hiInst := q' % (Λ.k + 1)
    let famIdx := q' / (Λ.k + 1)
    Λ.AUX + (famIdx * M + (hiInst * N + low)) * A + i

/-- Variables that legitimately arise in `Layout.formula`. -/
private def IsValidLayoutVar (Λ : Layout) (R v : ℕ) : Prop :=
  v = 0 ∨ v = 1 ∨
  (∃ t < Λ.N, ∃ f < Λ.RB, v = Λ.vRec t f) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, ∃ b < Λ.P, v = Λ.vArr j ℓ w b) ∨
  (∃ j < Λ.k, ∃ ℓ < Λ.L, ∃ w < Λ.N, v = Λ.vFlag j ℓ w) ∨
  (∃ fam : Family, fam ≠ .switch ∧ ∃ inst < Λ.count fam, ∃ i < Λ.A R, v = Λ.vAux R fam inst i)

private theorem packVar_zero (Λ : Layout) (R : ℕ) : packVar Λ R 0 = 0 := by
  have hAUX : 0 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

private theorem packVar_one (Λ : Layout) (R : ℕ) : packVar Λ R 1 = Λ.N * 8 := by
  have hAUX : 1 < Λ.AUX := by unfold Layout.AUX; omega
  simp [packVar, hAUX]

private theorem packVar_vRec (Λ : Layout) (R : ℕ) {t f : ℕ} (ht : t < Λ.N) (hf : f < Λ.RB) :
    packVar Λ R (Λ.vRec t f) = t + Λ.N * (1 + 8 * f) := by
  have hlt := Λ.vRec_lt_AUX ht hf
  have hm : Λ.vRec t f % 8 = 2 := by unfold Layout.vRec; omega
  have hq : Λ.vRec t f / 8 = t * Λ.RB + f := by unfold Layout.vRec; omega
  have hdiv : (t * Λ.RB + f) / Λ.RB = t := by
    rw [Nat.mul_comm, Nat.mul_add_div (layout_RB_pos Λ), Nat.div_eq_of_lt hf, add_zero]
  have hmod : (t * Λ.RB + f) % Λ.RB = f := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdiv, hmod]
  norm_num

private theorem packVar_vArr (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) (hb : b < Λ.P) :
    packVar Λ R (Λ.vArr j ℓ w b) = w + Λ.N * (2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)) := by
  have hlt : Λ.vArr j ℓ w b < Λ.AUX := by
    have := Λ.arrAt_lt_AUX (j := j) (ℓ := ℓ + 1) (w := w) (b := b) hj (by omega) hw hb
    simpa [Layout.arrAt] using this
  have hm : Λ.vArr j ℓ w b % 8 = 3 := by unfold Layout.vArr; omega
  have hq : Λ.vArr j ℓ w b / 8 = ((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b := by
    unfold Layout.vArr; omega
  have hdivP : (((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b) / Λ.P = (j * Λ.L + ℓ) * Λ.N + w := by
    rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div (layout_P_pos Λ), Nat.div_eq_of_lt hb, add_zero]
  have hmodP : (((j * Λ.L + ℓ) * Λ.N + w) * Λ.P + b) % Λ.P = b := by
    rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  have hdivN : ((j * Λ.L + ℓ) * Λ.N + w) / Λ.N = j * Λ.L + ℓ := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_div (layout_N_pos Λ), Nat.div_eq_of_lt hw, add_zero]
  have hmodN : ((j * Λ.L + ℓ) * Λ.N + w) % Λ.N = w := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivP, hmodP, hdivN, hmodN]
  norm_num

private theorem packVar_vFlag (Λ : Layout) (R : ℕ) {j ℓ w : ℕ} (hj : j < Λ.k) (hℓ : ℓ < Λ.L)
    (hw : w < Λ.N) :
    packVar Λ R (Λ.vFlag j ℓ w) = w + Λ.N * (3 + 8 * (j * Λ.L + ℓ)) := by
  have hlt := Λ.vFlag_lt_AUX hj hℓ hw
  have hm : Λ.vFlag j ℓ w % 8 = 4 := by unfold Layout.vFlag; omega
  have hq : Λ.vFlag j ℓ w / 8 = (j * Λ.L + ℓ) * Λ.N + w := by unfold Layout.vFlag; omega
  have hdivN : ((j * Λ.L + ℓ) * Λ.N + w) / Λ.N = j * Λ.L + ℓ := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_div (layout_N_pos Λ), Nat.div_eq_of_lt hw, add_zero]
  have hmodN : ((j * Λ.L + ℓ) * Λ.N + w) % Λ.N = w := by
    rw [Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  unfold packVar
  simp only [hlt, ↓reduceIte, hm, hq, hdivN, hmodN]
  norm_num

private theorem packVar_vAux_workMove (Λ : Layout) (R : ℕ) {t j i : ℕ}
    (ht : t < Λ.N - 1) (hj : j < Λ.k) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) i) =
      t + Λ.N * (4 + 8 * ((5 * max Λ.k 1 + j) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R .workMove (t * Λ.k + j) i < Λ.AUX := by unfold Layout.vAux; omega
  have hk_pos : 0 < Λ.k := by omega
  have hk' : max Λ.k 1 = Λ.k := max_eq_left hk_pos
  have hinst : t * Λ.k + j < Λ.MAXI := by
    have h1 : t * Λ.k + j < (Λ.N - 1) * Λ.k := by
      have := Nat.mul_add_lt_mul_of_lt_of_lt ht hj
      rwa [Nat.mul_comm] at this
    have h2 : (Λ.N - 1) * Λ.k ≤ Λ.N * (Λ.k + 1) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
    unfold Layout.MAXI; omega
  have hsub : Λ.vAux R .workMove (t * Λ.k + j) i - Λ.AUX =
      (5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i := by
    dsimp only [Layout.vAux, Family.index]; omega
  have hmodA : ((5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i) % Λ.A R = i := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdivA : ((5 * Λ.MAXI + (t * Λ.k + j)) * Λ.A R + i) / Λ.A R =
      5 * Λ.MAXI + (t * Λ.k + j) := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R), Nat.div_eq_of_lt hi, add_zero]
  have hdivM : (5 * Λ.MAXI + (t * Λ.k + j)) / Λ.MAXI = 5 := by
    rw [Nat.mul_comm 5, Nat.mul_add_div (layout_MAXI_pos Λ), Nat.div_eq_of_lt hinst, add_zero]
  have hmodM : (5 * Λ.MAXI + (t * Λ.k + j)) % Λ.MAXI = t * Λ.k + j := by
    rw [Nat.mul_comm 5, Nat.mul_add_mod, Nat.mod_eq_of_lt hinst]
  have hdivk : (t * Λ.k + j) / Λ.k = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
  have hmodk : (t * Λ.k + j) % Λ.k = j := by
    rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have htN : t < Λ.N := by omega
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hk', hdivk, hmodk,
    Nat.mod_eq_of_lt htN]

private theorem packVar_vAux_ne_workMove (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) (hwm : fam ≠ .workMove) {inst i : ℕ}
    (hinst : inst < Λ.count fam) (hi : i < Λ.A R) :
    packVar Λ R (Λ.vAux R fam inst i) =
      inst % Λ.N + Λ.N * (5 + 8 * ((fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i)) := by
  have hnotlt : ¬ Λ.vAux R fam inst i < Λ.AUX := by unfold Layout.vAux; omega
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have hne5 : fam.index ≠ 5 := by cases fam <;> first | decide | exact absurd rfl hwm
  have hsub : Λ.vAux R fam inst i - Λ.AUX = (fam.index * Λ.MAXI + inst) * Λ.A R + i := by
    unfold Layout.vAux; omega
  have hmodA : ((fam.index * Λ.MAXI + inst) * Λ.A R + i) % Λ.A R = i := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have hdivA : ((fam.index * Λ.MAXI + inst) * Λ.A R + i) / Λ.A R =
      fam.index * Λ.MAXI + inst := by
    rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R), Nat.div_eq_of_lt hi, add_zero]
  have hdivM : (fam.index * Λ.MAXI + inst) / Λ.MAXI = fam.index := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_div (layout_MAXI_pos Λ), Nat.div_eq_of_lt hM, add_zero]
  have hmodM : (fam.index * Λ.MAXI + inst) % Λ.MAXI = inst := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt hM]
  unfold packVar
  simp only [hnotlt, ↓reduceIte, hsub, hmodA, hdivA, hdivM, hmodM, hne5]

private theorem mul_add_lt_mul' {a b c d : ℕ} (hab : a < b) (hcd : c < d) :
    a * d + c < b * d := by
  have := Nat.mul_add_lt_mul_of_lt_of_lt hab hcd
  rwa [Nat.mul_comm d a] at this

private theorem packVar_low_high_spec (Λ : Layout) (R : ℕ) {v : ℕ}
    (hv : IsValidLayoutVar Λ R v) :
    unpackVar Λ R (packVar Λ R v) = v ∧
    packVar Λ R v / Λ.N < packedHighBound Λ R ∧
    packVar Λ R v < 2 ^ packedWidthR Λ R := by
  have hN_pos := layout_N_pos Λ
  have hclog : packedHighBound Λ R ≤ 2 ^ Nat.clog 2 (packedHighBound Λ R) :=
    Nat.le_pow_clog one_lt_two _
  have hlt_width : ∀ u, u / Λ.N < packedHighBound Λ R → u < 2 ^ packedWidthR Λ R := by
    intro u hu
    unfold packedWidthR
    rw [pow_add]
    change u < Λ.N * 2 ^ Nat.clog 2 (packedHighBound Λ R)
    have hdm := Nat.div_add_mod u Λ.N
    have hmod := Nat.mod_lt u hN_pos
    have h1 : Λ.N * (u / Λ.N) + u % Λ.N < Λ.N * packedHighBound Λ R := by
      have : u / Λ.N + 1 ≤ packedHighBound Λ R := hu
      have hmul := Nat.mul_le_mul_left Λ.N this
      rw [Nat.mul_add_one] at hmul
      omega
    exact (by omega : u < Λ.N * packedHighBound Λ R).trans_le (Nat.mul_le_mul_left Λ.N hclog)
  suffices h : unpackVar Λ R (packVar Λ R v) = v ∧ packVar Λ R v / Λ.N < packedHighBound Λ R from
    ⟨h.1, h.2, hlt_width _ h.2⟩
  rcases hv with rfl | rfl | ⟨t, ht, f, hf, rfl⟩ | ⟨j, hj, ℓ, hℓ, w, hw, b, hb, rfl⟩ |
    ⟨j, hj, ℓ, hℓ, w, hw, rfl⟩ | ⟨fam, hsw, inst, hinst, i, hi, rfl⟩
  · rw [packVar_zero]
    refine ⟨by simp [unpackVar], by unfold packedHighBound; simp⟩
  · rw [packVar_one]
    have hdiv : Λ.N * 8 / Λ.N = 8 := Nat.mul_div_right 8 hN_pos
    have hmod : Λ.N * 8 % Λ.N = 0 := Nat.mul_mod_right Λ.N 8
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    unfold unpackVar
    simp only [hdiv, show (8 : ℕ) % 8 = 0 by decide, ↓reduceIte]
  · rw [packVar_vRec Λ R ht hf]
    have hdiv : (t + Λ.N * (1 + 8 * f)) / Λ.N = 1 + 8 * f := by
      rw [Nat.add_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt ht, add_zero]
    have hmod : (t + Λ.N * (1 + 8 * f)) % Λ.N = t := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    unfold unpackVar Layout.vRec
    have hm : (1 + 8 * f) % 8 = 1 := by omega
    have hd : (1 + 8 * f) / 8 = f := by omega
    simp only [hdiv, hmod, hm, hd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  · rw [packVar_vArr Λ R hj hℓ hw hb]
    set p := (j * Λ.L + ℓ) * Λ.P + b
    have hdiv : (w + Λ.N * (2 + 8 * p)) / Λ.N = 2 + 8 * p := by
      rw [Nat.add_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hw, add_zero]
    have hmod : (w + Λ.N * (2 + 8 * p)) % Λ.N = w := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    have hp_lt : p < Λ.k * Λ.L * Λ.P := mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) hb
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    have hm : (2 + 8 * p) % 8 = 2 := by omega
    have hd : (2 + 8 * p) / 8 = p := by omega
    have hp_div : p / Λ.P = j * Λ.L + ℓ := by
      dsimp only [p]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div (layout_P_pos Λ),
        Nat.div_eq_of_lt hb, add_zero]
    have hp_mod : p % Λ.P = b := by
      dsimp only [p]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    unfold unpackVar Layout.vArr
    simp only [hdiv, hmod, hm, hd, hp_div, hp_mod, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  · rw [packVar_vFlag Λ R hj hℓ hw]
    set jl := j * Λ.L + ℓ
    have hdiv : (w + Λ.N * (3 + 8 * jl)) / Λ.N = 3 + 8 * jl := by
      rw [Nat.add_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hw, add_zero]
    have hmod : (w + Λ.N * (3 + 8 * jl)) % Λ.N = w := by
      rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
    have hjl_lt : jl < Λ.k * Λ.L * Λ.P :=
      (mul_add_lt_mul' hj hℓ).trans_le (Nat.le_mul_of_pos_right _ (layout_P_pos Λ))
    refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
    have hm : (3 + 8 * jl) % 8 = 3 := by omega
    have hd : (3 + 8 * jl) / 8 = jl := by omega
    unfold unpackVar Layout.vFlag
    simp only [hdiv, hmod, hm, hd, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    rfl
  · by_cases hwm : fam = .workMove
    · subst hwm
      change inst < (Λ.N - 1) * Λ.k at hinst
      have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
      have hk' : max Λ.k 1 = Λ.k := max_eq_left hk_pos
      have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
      have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
      have hinst_eq : inst = (inst / Λ.k) * Λ.k + inst % Λ.k := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod inst Λ.k).symm
      rw [hinst_eq, packVar_vAux_workMove Λ R ht hj hi]
      set t := inst / Λ.k
      set j := inst % Λ.k
      set p := (5 * max Λ.k 1 + j) * Λ.A R + i
      have htN : t < Λ.N := by omega
      have hdiv : (t + Λ.N * (4 + 8 * p)) / Λ.N = 4 + 8 * p := by
        rw [Nat.add_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt htN, add_zero]
      have hmod : (t + Λ.N * (4 + 8 * p)) % Λ.N = t := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt htN]
      have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R :=
        mul_add_lt_mul' (by rw [hk']; omega) hi
      refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
      have hm : (4 + 8 * p) % 8 = 4 := by omega
      have hd : (4 + 8 * p) / 8 = p := by omega
      have hp_mod : p % Λ.A R = i := by
        dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have hp_div : p / Λ.A R = 5 * max Λ.k 1 + j := by
        dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R),
          Nat.div_eq_of_lt hi, add_zero]
      have hq_mod : (5 * Λ.k + j) % Λ.k = j := by
        rw [Nat.mul_comm 5, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hq_div : (5 * Λ.k + j) / Λ.k = 5 := by
        rw [Nat.mul_comm 5, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
      unfold unpackVar Layout.vAux
      simp only [hdiv, hmod, hm, hd, hp_mod, hp_div, hk', hq_mod, hq_div,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
      rfl
    · rw [packVar_vAux_ne_workMove Λ R hsw hwm hinst hi]
      have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
      have hhi : inst / Λ.N < Λ.k + 1 := by
        rw [Nat.div_lt_iff_lt_mul hN_pos, Nat.mul_comm]
        exact hM
      have hlo : inst % Λ.N < Λ.N := Nat.mod_lt _ hN_pos
      have hfam : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
      set p := (fam.index * (Λ.k + 1) + inst / Λ.N) * Λ.A R + i
      have hdiv : (inst % Λ.N + Λ.N * (5 + 8 * p)) / Λ.N = 5 + 8 * p := by
        rw [Nat.add_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hlo, add_zero]
      have hmod : (inst % Λ.N + Λ.N * (5 + 8 * p)) % Λ.N = inst % Λ.N := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
      have hp_lt : p < 7 * (Λ.k + 1) * Λ.A R :=
        mul_add_lt_mul' (mul_add_lt_mul' hfam hhi) hi
      refine ⟨?_, by rw [hdiv]; unfold packedHighBound; omega⟩
      have hm : (5 + 8 * p) % 8 = 5 := by omega
      have hd : (5 + 8 * p) / 8 = p := by omega
      have hp_mod : p % Λ.A R = i := by
        dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have hp_div : p / Λ.A R = fam.index * (Λ.k + 1) + inst / Λ.N := by
        dsimp only [p]; rw [Nat.mul_comm _ (Λ.A R), Nat.mul_add_div (layout_A_pos Λ R),
          Nat.div_eq_of_lt hi, add_zero]
      have hq_mod : (fam.index * (Λ.k + 1) + inst / Λ.N) % (Λ.k + 1) = inst / Λ.N := by
        rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt hhi]
      have hq_div : (fam.index * (Λ.k + 1) + inst / Λ.N) / (Λ.k + 1) = fam.index := by
        rw [Nat.mul_comm fam.index, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hhi,
          add_zero]
      have hdm : inst / Λ.N * Λ.N + inst % Λ.N = inst := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod inst Λ.N
      unfold unpackVar Layout.vAux
      simp only [hdiv, hmod, hm, hd, hp_mod, hp_div, hq_mod, hq_div, hdm,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide,
        show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]

/-! ### Part B: Every variable in `Layout.famGates` is a valid layout variable -/

private def GateVarsValid (P : ℕ → Prop) (g : Gate) : Prop :=
  P g.out ∧ P g.a ∧ P g.b ∧ P g.c

private theorem gateVarsValid_eqGadget {P : ℕ → Prop} {β tt : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 2 * ps.length, P (β + i)) :
    ∀ g ∈ eqGadget β tt ps, GateVarsValid P g := by
  intro g hg
  simp only [eqGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, hβ _ (by omega), h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 2 * i - 1 = β + (2 * i - 1) by omega]; exact hβ _ (by omega)

private theorem gateVarsValid_ltGadget {P : ℕ → Prop} {β ff : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (hff : P ff) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 5 * ps.length, P (β + i)) :
    ∀ g ∈ ltGadget β ff ps, GateVarsValid P g := by
  intro g hg
  simp only [ltGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl | rfl | rfl | rfl⟩ := hg
  · have hp := hps _ (List.getD_mem (0, 0) hi); exact ⟨hβ _ (by omega), hp.1, hp.2, h0⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, h0, h0⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.2, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hβ _ (by omega), ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact hff
    · rw [show β + 5 * i - 1 = β + (5 * i - 1) by omega]; exact hβ _ (by omega)
  · exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), h0⟩

private theorem gateVarsValid_addGadget {P : ℕ → Prop} {β tt vP vQ : ℕ} {ps : List (ℕ × ℕ)}
    (h0 : P 0) (htt : P tt) (hP : P vP) (hQ : P vQ) (hps : ∀ p ∈ ps, P p.1 ∧ P p.2)
    (hβ : ∀ i < 9 * ps.length, P (β + i)) :
    ∀ g ∈ addGadget β tt vP vQ ps, GateVarsValid P g := by
  intro g hg
  simp only [addGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, h | h | h | h | h | h | h | h | h⟩ := hg <;> subst h
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    refine ⟨hβ _ (by omega), hp.1, ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - 8 = β + (9 * i - 8) by omega]; exact hβ _ (by omega)
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - 8 = β + (9 * i - 8) by omega]; exact hβ _ (by omega)
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, h0, h0⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - 5 = β + (9 * i - 5) by omega]; exact hβ _ (by omega)
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - 5 = β + (9 * i - 5) by omega]; exact hβ _ (by omega)
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.1, hQ⟩
  · exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hβ _ (by omega),
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hP⟩
  · have hp := hps _ (List.getD_mem (0, 0) hi)
    exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), hp.2,
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_,
      by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), h0⟩
    dsimp only; split_ifs with hi0
    · exact htt
    · rw [show β + 9 * i - 1 = β + (9 * i - 1) by omega]; exact hβ _ (by omega)

private theorem gateVarsValid_matchGadget {P : ℕ → Prop} {β tt : ℕ} {lits : List (ℕ × Bool)}
    (h0 : P 0) (htt : P tt) (hl : ∀ l ∈ lits, P l.1)
    (hβ : ∀ i < 2 * lits.length, P (β + i)) :
    ∀ g ∈ matchGadget β tt lits, GateVarsValid P g := by
  intro g hg
  simp only [matchGadget, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  obtain ⟨i, hi, rfl | rfl⟩ := hg
  · exact ⟨hβ _ (by omega), hl _ (List.getD_mem (0, true) hi), h0, h0⟩
  · refine ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hi0
      · exact htt
      · rw [show β + 2 * i - 1 = β + (2 * i - 1) by omega]; exact hβ _ (by omega)
    · dsimp only; split_ifs
      · exact hl _ (List.getD_mem (0, true) hi)
      · exact hβ _ (by omega)

private theorem gateVarsValid_tableGadget {P : ℕ → Prop} {β tt ff w : ℕ}
    {pats : List (List (ℕ × Bool))}
    (h0 : P 0) (htt : P tt) (hff : P ff)
    (hpats : ∀ π ∈ pats, π.length = w ∧ ∀ l ∈ π, P l.1)
    (hβ : ∀ i < 2 * w * pats.length + pats.length, P (β + i)) :
    ∀ g ∈ tableGadget β tt ff w pats, GateVarsValid P g := by
  intro g hg
  simp only [tableGadget, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨r, hr, hg⟩ | ⟨r, hr, rfl⟩
  · have hπ := hpats _ (List.getD_mem [] hr)
    refine gateVarsValid_matchGadget h0 htt hπ.2 (fun i hi => ?_) g hg
    rw [Nat.add_assoc]
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by
      calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
        _ ≤ 2 * w * pats.length := Nat.mul_le_mul_left _ hr
    exact hβ _ (by rw [hπ.1] at hi; omega)
  · refine ⟨by rw [Nat.add_assoc]; exact hβ _ (by omega), ?_, ?_, h0⟩
    · dsimp only; split_ifs with hr0
      · exact hff
      · rw [show β + 2 * w * pats.length + r - 1 = β + (2 * w * pats.length + r - 1) by omega]
        exact hβ _ (by omega)
    · have hπ := hpats _ (List.getD_mem [] hr)
      dsimp only [matchOut]
      split_ifs with hlen0
      · exact htt
      · rw [show β + 2 * w * r + 2 * (pats.getD r []).length - 1 =
          β + (2 * w * r + 2 * (pats.getD r []).length - 1) by omega]
        have hmul : 2 * w * r + 2 * w ≤ 2 * w * pats.length := by
          calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
            _ ≤ 2 * w * pats.length := Nat.mul_le_mul_left _ hr
        exact hβ _ (by rw [hπ.1]; omega)

private theorem isValidLayoutVar_pay0 (Λ : Layout) (R : ℕ) {j t b : ℕ}
    (hj : j < Λ.k) (ht : t < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.pay0 j t b) := by
  have hW_pos : 0 < Λ.W := by unfold Layout.W Layout.τ; omega
  have hpos : Λ.offPos j + (Λ.W - 1) < Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB
    rw [Nat.mul_comm Λ.k] at *
    omega
  have htape : Λ.offTape j + 7 < Λ.RB := by
    unfold Layout.offTape Layout.RB Layout.C; omega
  unfold Layout.pay0 Layout.vTT Layout.vFF
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by omega, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨t, ht, _, by unfold Layout.P at hb; omega, rfl⟩))

private theorem isValidLayoutVar_arrAt (Λ : Layout) (R : ℕ) {j ℓ w b : ℕ}
    (hj : j < Λ.k) (hℓ : ℓ ≤ Λ.L) (hw : w < Λ.N) (hb : b < Λ.P) :
    IsValidLayoutVar Λ R (Λ.arrAt j ℓ w b) := by
  unfold Layout.arrAt
  split_ifs with h0
  · exact isValidLayoutVar_pay0 Λ R hj hw hb
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, ℓ - 1, by omega, w, hw, b, hb, rfl⟩)))

private theorem isValidLayoutVar_fieldLits (Λ : Layout) (R : ℕ) {t off : ℕ} {bs : List Bool}
    (ht : t < Λ.N) (hoff : off + bs.length ≤ Λ.RB) :
    ∀ l ∈ Λ.fieldLits t off bs, IsValidLayoutVar Λ R l.1 := by
  intro l hl
  simp only [Layout.fieldLits, List.mem_map, List.mem_range] at hl
  obtain ⟨i, hi, rfl⟩ := hl
  exact Or.inr (Or.inr (Or.inl ⟨t, ht, off + i, by omega, rfl⟩))

private theorem isValidLayoutVar_vAux_add (Λ : Layout) (R : ℕ) {fam : Family} (hsw : fam ≠ .switch)
    {inst : ℕ} (hinst : inst < Λ.count fam) (i : ℕ) (hi : i < Λ.A R) :
    IsValidLayoutVar Λ R (Λ.vAux R fam inst 0 + i) := by
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fam, hsw, inst, hinst, i, hi, ?_⟩))))
  unfold Layout.vAux; omega

private theorem gateVarsValid_famGates (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) {fam : Family} {inst : ℕ} (hinst : inst < Λ.count fam) :
    ∀ g ∈ Λ.famGates D X fam inst, GateVarsValid (IsValidLayoutVar Λ D.pairs.length) g := by
  set R := D.pairs.length
  set P := IsValidLayoutVar Λ R
  have h0 : P 0 := Or.inl rfl
  have h1 : P 1 := Or.inr (Or.inl rfl)
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hW : Λ.W = Λ.τ + 2 := rfl
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  intro g hg
  unfold Layout.famGates at hg
  cases fam with
  | consts =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .consts) (by decide) hinst
    simp only [Layout.famDefs, Layout.famCons, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨by simpa using hv 0 (by omega), h1, h0, h0⟩
    · exact ⟨h0, h0, h0, h0⟩
    · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
  | init =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .init) (by decide) hinst
    have hlits : ∀ l ∈ Λ.initLits D, P l.1 := by
      intro l hl
      simp only [Layout.initLits, List.mem_append, List.mem_flatMap, List.mem_range] at hl
      rcases hl with (hl | ⟨j, hj, hl⟩) | hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega) (by rw [hD.q0]; omega) l hl
      · have hoff : Λ.offPos j + Λ.W ≤ Λ.RB := by
          have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
          unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
        exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [BitString.length_lowBits]; exact hoff) l hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [Layout.length_two]; omega) l hl
    have hlen : (Λ.initLits D).length = Λ.S + Λ.k * Λ.W + 2 := by
      simp only [Layout.initLits, List.length_append, Layout.length_fieldLits, Layout.length_two,
        hD.q0]
      have hfm : ((List.range Λ.k).flatMap fun j =>
          Λ.fieldLits 0 (Λ.offPos j) (BitString.lowBits Λ.W Λ.N)).length = Λ.k * Λ.W := by
        induction Λ.k with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, Layout.length_fieldLits, BitString.length_lowBits,
            Nat.succ_mul]
      omega
    rcases List.mem_append.mp hg with hg | hg
    · exact gateVarsValid_matchGadget h0 h0 hlits (fun i hi => hv i (by omega)) g hg
    · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
      refine ⟨h0, ?_, h0, h0⟩
      unfold matchOut; split_ifs with hm
      · exact h0
      · rw [show Λ.vAux R .init inst 0 + 2 * (Λ.initLits D).length - 1 =
          Λ.vAux R .init inst 0 + (2 * (Λ.initLits D).length - 1) by omega]
        exact hv _ (by omega)
  | final =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .final) (by decide) hinst
    have hlits : ∀ l ∈ Λ.finalLits D, P l.1 := by
      intro l hl
      simp only [Layout.finalLits, List.mem_append] at hl
      rcases hl with hl | hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega) (by rw [hD.halt]; omega) l hl
      · exact isValidLayoutVar_fieldLits Λ R (by omega)
          (by simp only [Layout.length_two]; omega) l hl
    have hlen : (Λ.finalLits D).length = Λ.S + 2 := by
      simp only [Layout.finalLits, List.length_append, Layout.length_fieldLits, Layout.length_two,
        hD.halt]
    rcases List.mem_append.mp hg with hg | hg
    · exact gateVarsValid_matchGadget h0 h0 hlits (fun i hi => hv i (by omega)) g hg
    · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
      refine ⟨h0, ?_, h0, h0⟩
      unfold matchOut; split_ifs with hm
      · exact h0
      · rw [show Λ.vAux R .final inst 0 + 2 * (Λ.finalLits D).length - 1 =
          Λ.vAux R .final inst 0 + (2 * (Λ.finalLits D).length - 1) by omega]
        exact hv _ (by omega)
  | step =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .step) (by decide) hinst
    change inst < Λ.N - 1 at hinst
    have hpats : ∀ π ∈ Λ.stepPats D inst, π.length = 2 * Λ.C ∧ ∀ l ∈ π, P l.1 := by
      intro π hπ
      simp only [Layout.stepPats, List.mem_map] at hπ
      obtain ⟨bs, -, rfl⟩ := hπ
      refine ⟨by simp, fun l hl => ?_⟩
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      dsimp only
      split_ifs with h
      · exact Or.inr (Or.inr (Or.inl ⟨inst, by omega, i, by omega, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨inst + 1, by omega, i - Λ.C, by omega, rfl⟩))
    have hplen : (Λ.stepPats D inst).length = R := by simp [Layout.stepPats, R]
    have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
    rcases List.mem_append.mp hg with hg | hg
    · exact gateVarsValid_tableGadget h0 h0 h1 hpats
        (fun i hi => hv i (by rw [hplen, hmul] at hi; omega)) g hg
    · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
      refine ⟨h0, ?_, h0, h0⟩
      unfold tableOut; split_ifs with hR0
      · exact h1
      · rw [show Λ.vAux R .step inst 0 + 2 * (2 * Λ.C) * (Λ.stepPats D inst).length +
          (Λ.stepPats D inst).length - 1 =
          Λ.vAux R .step inst 0 + (2 * (2 * Λ.C) * (Λ.stepPats D inst).length +
            (Λ.stepPats D inst).length - 1) by omega]
        exact hv _ (by rw [hplen, hmul]; omega)
  | inSym =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .inSym) (by decide) hinst
    change inst < Λ.N at hinst
    have hlits : ∀ l ∈ Λ.inSymLits X inst, P l.1 :=
      isValidLayoutVar_fieldLits Λ R hinst (by simp only [Layout.length_two]; omega)
    have hlen : (Λ.inSymLits X inst).length = 2 := by simp [Layout.inSymLits]
    rcases List.mem_append.mp hg with hg | hg
    · exact gateVarsValid_matchGadget h0 h0 hlits (fun i hi => hv i (by omega)) g hg
    · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
      refine ⟨h0, ?_, h0, h0⟩
      unfold matchOut; split_ifs with hm
      · exact h0
      · rw [show Λ.vAux R .inSym inst 0 + 2 * (Λ.inSymLits X inst).length - 1 =
          Λ.vAux R .inSym inst 0 + (2 * (Λ.inSymLits X inst).length - 1) by omega]
        exact hv _ (by omega)
  | workMove =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .workMove) (by decide) hinst
    change inst < (Λ.N - 1) * Λ.k at hinst
    have hk_pos : 0 < Λ.k := Nat.pos_of_ne_zero fun h => by simp [h] at hinst
    have ht : inst / Λ.k < Λ.N - 1 := (Nat.div_lt_iff_lt_mul hk_pos).2 hinst
    have hj : inst % Λ.k < Λ.k := Nat.mod_lt _ hk_pos
    have hpos : Λ.offPos (inst % Λ.k) + Λ.W ≤ Λ.RB := by
      have : Λ.W * (inst % Λ.k) + Λ.W ≤ Λ.W * Λ.k := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
    have htape : Λ.offTape (inst % Λ.k) + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
    have hps : ∀ p ∈ Λ.posPairs (inst / Λ.k) (inst % Λ.k), P p.1 ∧ P p.2 := by
      intro p hp
      simp only [Layout.posPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact ⟨Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩)),
        Or.inr (Or.inr (Or.inl ⟨inst / Λ.k + 1, by omega, _, by omega, rfl⟩))⟩
    have hP4 : P (Λ.vRec (inst / Λ.k) (Λ.offTape (inst % Λ.k) + 4)) :=
      Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩))
    have hP5 : P (Λ.vRec (inst / Λ.k) (Λ.offTape (inst % Λ.k) + 5)) :=
      Or.inr (Or.inr (Or.inl ⟨inst / Λ.k, by omega, _, by omega, rfl⟩))
    rcases List.mem_append.mp hg with hg | hg
    · refine gateVarsValid_addGadget h0 h0 hP4 hP5 hps (fun i hi => hv i ?_) g hg
      simp only [Layout.posPairs, List.length_map, List.length_range] at hi; omega
    · simp only [Layout.famCons, List.mem_singleton] at hg; subst hg
      refine ⟨h0, ?_, h0, h0⟩
      unfold addOut; split_ifs with hm
      · exact h0
      · rw [show Λ.vAux R .workMove inst 0 + 9 * Λ.W - 1 =
          Λ.vAux R .workMove inst 0 + (9 * Λ.W - 1) by omega]
        exact hv _ (by omega)
  | sorted =>
    have hv := isValidLayoutVar_vAux_add Λ R (fam := .sorted) (by decide) hinst
    change inst < Λ.k * Λ.N at hinst
    have hj : inst / Λ.N < Λ.k := (Nat.div_lt_iff_lt_mul hN0).2 hinst
    have hu : inst % Λ.N < Λ.N := Nat.mod_lt _ hN0
    by_cases h0u : inst % Λ.N = 0
    · simp only [Layout.famDefs, Layout.famCons, h0u, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      rcases hg with (rfl | rfl) | (rfl | rfl)
      · exact ⟨by simpa using hv 0 (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0, h0⟩
      · exact ⟨hv 1 (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0, h0⟩
      · exact ⟨h0, by simpa using hv 0 (by omega), h0, h0⟩
      · exact ⟨h0, hv 1 (by omega), h0, h0⟩
    · simp only [Layout.famDefs, Layout.famCons, h0u, ↓reduceIte, List.mem_append] at hg
      have hkp : ∀ p ∈ Λ.keyPairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := by
        intro p hp
        simp only [Layout.keyPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        exact ⟨isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega)⟩
      have hsp : ∀ p ∈ Λ.samePairs (inst / Λ.N) (inst % Λ.N), P p.1 ∧ P p.2 := by
        intro p hp
        simp only [Layout.samePairs, List.mem_map, List.mem_range] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        exact ⟨isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega),
          isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega)⟩
      rcases hg with ((hg | hg) | hg) | hg
      · refine gateVarsValid_ltGadget h0 h1 hkp (fun i hi => hv i ?_) g hg
        simp only [Layout.keyPairs, List.length_map, List.length_range] at hi; omega
      · refine gateVarsValid_eqGadget h0 h0 hsp (fun i hi => ?_) g hg
        simp only [Layout.samePairs, List.length_map, List.length_range] at hi
        rw [Nat.add_assoc]; exact hv _ (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact ⟨by rw [Nat.add_assoc]; exact hv _ (by omega),
            isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega),
            isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0⟩
        · exact ⟨by rw [Nat.add_assoc, Nat.add_assoc]; exact hv _ (by omega),
            isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega),
            isValidLayoutVar_arrAt Λ R hj le_rfl (by omega) (by omega), h0⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have hltOut : P (ltOut (Λ.vAux R .sorted inst 0) Layout.vFF (Λ.τ + Λ.W)) := by
          unfold ltOut; split_ifs with hm
          · exact h1
          · rw [show Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) - 1 =
              Λ.vAux R .sorted inst 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
            exact hv _ (by omega)
        have heqOut : P (eqOut (Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W)) Layout.vTT Λ.W) := by
          unfold eqOut; split_ifs with hm
          · exact h0
          · rw [show Λ.vAux R .sorted inst 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
              Λ.vAux R .sorted inst 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
            exact hv _ (by omega)
        rcases hg with rfl | rfl | rfl | rfl | rfl
        · exact ⟨h0, hltOut, h0, h0⟩
        · exact ⟨h0, heqOut, by rw [Nat.add_assoc]; exact hv _ (by omega), h0⟩
        · exact ⟨h0, heqOut, by rw [Nat.add_assoc, Nat.add_assoc]; exact hv _ (by omega), h0⟩
        · exact ⟨h0, isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega), heqOut, h0⟩
        · exact ⟨h0, isValidLayoutVar_arrAt Λ R hj le_rfl hu (by omega), heqOut, h0⟩
  | switch =>
    change inst < Λ.k * Λ.L * Λ.N * Λ.P at hinst
    have hP0 := layout_P_pos Λ
    have hb : inst % Λ.P < Λ.P := Nat.mod_lt _ hP0
    have h1i : inst / Λ.P < Λ.k * Λ.L * Λ.N := (Nat.div_lt_iff_lt_mul hP0).2 hinst
    have hw : inst / Λ.P % Λ.N < Λ.N := Nat.mod_lt _ hN0
    have h2i : inst / Λ.P / Λ.N < Λ.k * Λ.L := (Nat.div_lt_iff_lt_mul hN0).2 h1i
    have hL0 := layout_L_pos Λ
    have hℓ : inst / Λ.P / Λ.N % Λ.L < Λ.L := Nat.mod_lt _ hL0
    have hj : inst / Λ.P / Λ.N / Λ.L < Λ.k := (Nat.div_lt_iff_lt_mul hL0).2 h2i
    have he := Λ.expo_lt hℓ
    simp only [Layout.famDefs, Layout.famCons, List.nil_append, List.mem_singleton] at hg
    subst hg
    exact ⟨isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L + 1) (by omega) hw hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega) (partner_lt he hw) hb,
      isValidLayoutVar_arrAt Λ R hj (ℓ := inst / Λ.P / Λ.N % Λ.L) (by omega) hw hb,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, hj, _, hℓ, _, lt_of_le_of_lt (low_le _ _) hw, rfl⟩))))⟩

private theorem fst_mem_gateClause {g : Gate} {s : ℕ} {l : ℕ × Bool} (hl : l ∈ g.clause s) :
    l.1 = g.out ∨ l.1 = g.a ∨ l.1 = g.b ∨ l.1 = g.c := by
  unfold Gate.clause at hl
  dsimp only at hl
  split_ifs at hl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
    rcases hl with rfl | rfl | rfl <;> simp

private theorem isValidLayoutVar_of_mem_clauseAt (Λ : Layout) (D : MachineData)
    (X : ℕ → Option Bool) (hD : D.Fits Λ) {i : ℕ} {l : ℕ × Bool}
    (hl : l ∈ Λ.clauseAt D X i) : IsValidLayoutVar Λ D.pairs.length l.1 := by
  unfold Layout.clauseAt Layout.blockClause at hl
  split_ifs at hl with hc hb
  · rw [Layout.countAt_index] at hc
    have hi : i / 4 < Λ.count .switch := by omega
    rw [Layout.famGatesAt_index] at hl
    have hv := gateVarsValid_famGates Λ D X hD hi _ (List.getD_mem default Nat.one_pos)
    rcases fst_mem_gateClause hl with h | h | h | h <;> rw [h]
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2
  · obtain ⟨hinst, hj⟩ := hb
    obtain ⟨fam, hfam⟩ := Family.exists_index_eq (Λ.lt_eight_of_lt_countAt hinst)
    rw [← hfam, Λ.countAt_index fam] at hinst
    rw [← hfam, Layout.famGatesAt_index] at hj hl
    have hv := gateVarsValid_famGates Λ D X hD hinst _ (List.getD_mem default hj)
    rcases fst_mem_gateClause hl with h | h | h | h <;> rw [h]
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2
  · simp only [Layout.tautClause, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact Or.inl rfl

/-! ### Part C: Packed `PolySuccinctReduction` and `E^NP` witness language -/

private def packedClauseAt (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) (i : ℕ) :
    Clause ℕ :=
  (Λ.clauseAt D X i).relabel (packVar Λ D.pairs.length)

private def packedFormula (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool) : CNF ℕ :=
  (List.range (2 ^ Λ.addressBits D.pairs.length)).map (packedClauseAt Λ D X)

private theorem eval_packedFormula_eq (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (a : ℕ → Bool) :
    (packedFormula Λ D X).eval a = (Λ.formula D X).eval (a ∘ packVar Λ D.pairs.length) := by
  rw [Bool.eq_iff_iff, packedFormula, Layout.formula, CNF.eval_map_eq_true_iff,
    CNF.eval_map_eq_true_iff]
  refine forall₂_congr fun i _ => ?_
  simp only [packedClauseAt, Clause.eval_relabel]

private theorem satisfiable_packedFormula_iff (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    (hD : D.Fits Λ) :
    (packedFormula Λ D X).Satisfiable ↔ (Λ.formula D X).Satisfiable := by
  constructor
  · rintro ⟨a, ha⟩
    rw [eval_packedFormula_eq] at ha
    exact ⟨a ∘ packVar Λ D.pairs.length, ha⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ ∘ unpackVar Λ D.pairs.length, ?_⟩
    rw [eval_packedFormula_eq, ← hσ]
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, s, hvs⟩ := CNF.mem_vars.1 hv
    rw [Layout.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hval := isValidLayoutVar_of_mem_clauseAt Λ D X hD hvs
    simp only [Function.comp_apply, (packVar_low_high_spec Λ D.pairs.length hval).1]

/-! ### Part D: Polynomial-time certificates for `packedWidthR` and `packedClauseAt` -/

private theorem schedule_eq_flatMap (τ : ℕ) : schedule τ = (List.range τ).flatMap fun d =>
    ((List.range (d + 1)).reverse.map fun e => (d + 1, e)) := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    rw [schedule, ih, List.range_succ (n := τ), List.flatMap_append]
    simp [List.range_succ]

private theorem poly_packed_schedule : ComputableInPolyTime schedule encUnary
    (encList (encProd encUnary encUnary)) := by
  have h : ComputableInPolyTime
      (fun τ => (List.range τ).flatMap fun d =>
        (List.range (d + 1)).reverse.map fun e => (d + 1, e))
      encUnary (encList (encProd encUnary encUnary)) := by
    polytime
  simpa only [← schedule_eq_flatMap] using h

private theorem computableInPolyTime_layout_L (spec : PackedSpec) :
    ComputableInPolyTime (fun x => (spec.layout x).L) encBits encUnary := by
  have hτ : ComputableInPolyTime (fun x => (spec.layout x).τ) encBits encUnary := by
    unfold PackedSpec.layout Layout.τ; polytime
  have hsch := poly_packed_schedule.comp hτ
  exact ((ComputableInPolyTime.length (encProd encUnary encUnary)).comp hsch).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_packedHighBound (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encNat := by
  open ComputableInPolyTime in
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hτ : ComputableInPolyTime (fun x => (spec.layout x).τ) encBits encUnary :=
    unary_add' (unary_add' hlen (const spec.κ)) (const 1)
  have hW : ComputableInPolyTime (fun x => (spec.layout x).W) encBits encUnary :=
    unary_add' hτ (const 2)
  have hC : ComputableInPolyTime (fun x => (spec.layout x).C) encBits encUnary :=
    const (spec.S + 8 + 8 * spec.k)
  have hRB : ComputableInPolyTime (fun x => (spec.layout x).RB) encBits encUnary :=
    unary_add' hC (unary_mul' (const spec.k) hW)
  have hP : ComputableInPolyTime (fun x => (spec.layout x).P) encBits encUnary :=
    unary_add' (unary_add' hτ hW) (const 4)
  have hL : ComputableInPolyTime (fun x => (spec.layout x).L) encBits encUnary :=
    computableInPolyTime_layout_L spec
  have hA : ComputableInPolyTime (fun x => (spec.layout x).A spec.D.pairs.length)
      encBits encUnary :=
    unary_add' (unary_add' (unary_add' (unary_add' (unary_add' (unary_add' (unary_add'
      (unary_mul' (const 2) (unary_add' (unary_add' (const spec.S) (unary_mul' (const spec.k) hW))
        (const 2)))
      (unary_mul' (unary_mul' (const 4) hC) (const spec.D.pairs.length)))
      (const spec.D.pairs.length))
      (const 4))
      (unary_mul' (const 9) hW))
      (unary_mul' (const 5) (unary_add' hτ hW)))
      (unary_mul' (const 2) hW))
      (const 4)
  have hu : ComputableInPolyTime (fun x => packedHighBound (spec.layout x) spec.D.pairs.length)
      encBits encUnary :=
    unary_mul' (const 8)
      (unary_add' (unary_add' (unary_add' hRB
        (unary_mul' (unary_mul' (const spec.k) hL) hP))
        (unary_mul' (const (7 * (spec.k + 1))) hA))
        (const 2))
  exact unary_to_binary.comp hu

private theorem computableInPolyTime_packedWidthR (spec : PackedSpec) :
    ComputableInPolyTime (fun x => packedWidthR (spec.layout x) spec.D.pairs.length)
      encBits encUnary := by
  open ComputableInPolyTime in
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hτ : ComputableInPolyTime (fun x => (spec.layout x).τ) encBits encUnary :=
    unary_add' (unary_add' hlen (const spec.κ)) (const 1)
  have hclog := binary_clog_two.comp (computableInPolyTime_packedHighBound spec)
  exact unary_add' hτ hclog

private theorem computableInPolyTime_packVar (spec : PackedSpec) :
    ComputableInPolyTime (fun p : List Bool × ℕ =>
        packVar (spec.layout p.1) spec.D.pairs.length p.2)
      (encProd encBits encNat) encNat := by
  open ComputableInPolyTime in
  let In := List Bool × ℕ
  let encIn := encProd encBits encNat
  have hx := fst encBits encNat
  have hv := snd encBits encNat
  have hlen : ComputableInPolyTime (fun p : In => p.1.length) encIn encUnary :=
    ((encoding_length encBits).comp hx).of_enc_eq fun _ => rfl
  have hτ : ComputableInPolyTime (fun p : In => (spec.layout p.1).τ) encIn encUnary :=
    unary_add' (unary_add' hlen (const spec.κ)) (const 1)
  have hN : ComputableInPolyTime (fun p : In => (spec.layout p.1).N) encIn encNat :=
    binary_two_pow.comp hτ
  have hW : ComputableInPolyTime (fun p : In => (spec.layout p.1).W) encIn encUnary :=
    unary_add' hτ (const 2)
  have hC : ComputableInPolyTime (fun p : In => (spec.layout p.1).C) encIn encUnary :=
    const (spec.S + 8 + 8 * spec.k)
  have hRB : ComputableInPolyTime (fun p : In => (spec.layout p.1).RB) encIn encNat :=
    unary_to_binary.comp (unary_add' hC (unary_mul' (const spec.k) hW))
  have hP : ComputableInPolyTime (fun p : In => (spec.layout p.1).P) encIn encNat :=
    unary_to_binary.comp (unary_add' (unary_add' hτ hW) (const 4))
  have hL : ComputableInPolyTime (fun p : In => (spec.layout p.1).L) encIn encNat :=
    unary_to_binary.comp ((computableInPolyTime_layout_L spec).comp hx)
  have hA : ComputableInPolyTime (fun p : In => (spec.layout p.1).A spec.D.pairs.length)
      encIn encNat :=
    unary_to_binary.comp (unary_add' (unary_add' (unary_add' (unary_add' (unary_add' (unary_add'
      (unary_add'
        (unary_mul' (const 2) (unary_add' (unary_add' (const spec.S) (unary_mul' (const spec.k) hW))
          (const 2)))
        (unary_mul' (unary_mul' (const 4) hC) (const spec.D.pairs.length)))
        (const spec.D.pairs.length))
        (const 4))
        (unary_mul' (const 9) hW))
        (unary_mul' (const 5) (unary_add' hτ hW)))
        (unary_mul' (const 2) hW))
        (const 4))
  have hM : ComputableInPolyTime (fun p : In => (spec.layout p.1).MAXI) encIn encNat :=
    binary_mul' hN (const (spec.k + 1))
  have hAUX : ComputableInPolyTime (fun p : In => (spec.layout p.1).AUX) encIn encNat :=
    binary_add' (binary_mul' (const 8)
      (binary_add' (binary_mul' hN hRB)
        (binary_mul' (binary_mul' (binary_add' (binary_mul' (const spec.k) hL) (const 1)) hN)
          (binary_add' hP (const 1))))) (const 8)
  have hm := binary_mod' hv (const 8)
  have hq := binary_div' hv (const 8)
  have hqP := binary_div' hq hP
  have hbranchLT : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1
        let m := p.2 % 8
        let q := p.2 / 8
        if m = 0 then 0
        else if m = 1 then Λ.N * 8
        else if m = 2 then q / Λ.RB + Λ.N * (1 + 8 * (q % Λ.RB))
        else if m = 3 then (q / Λ.P) % Λ.N + Λ.N * (2 + 8 * ((q / Λ.P / Λ.N) * Λ.P + q % Λ.P))
        else if m = 4 then q % Λ.N + Λ.N * (3 + 8 * (q / Λ.N))
        else 0) encIn encNat :=
    ((decide_eq' hm (const 0)).ite (const 0)
      ((decide_eq' hm (const 1)).ite (binary_mul' hN (const 8))
        ((decide_eq' hm (const 2)).ite
          (binary_add' (binary_div' hq hRB)
            (binary_mul' hN (binary_add' (const 1) (binary_mul' (const 8) (binary_mod' hq hRB)))))
          ((decide_eq' hm (const 3)).ite
            (binary_add' (binary_mod' hqP hN)
              (binary_mul' hN (binary_add' (const 2)
                (binary_mul' (const 8)
                  (binary_add' (binary_mul' (binary_div' hqP hN) hP) (binary_mod' hq hP))))))
            ((decide_eq' hm (const 4)).ite
              (binary_add' (binary_mod' hq hN)
                (binary_mul' hN (binary_add' (const 3)
                  (binary_mul' (const 8) (binary_div' hq hN)))))
              (const 0)))))).of_enc_eq fun p =>
      congrArg encNat (by simp only [decide_eq_true_eq])
  have hr := binary_sub' hv hAUX
  have hi := binary_mod' hr hA
  have hqA := binary_div' hr hA
  have hfam := binary_div' hqA hM
  have hinst := binary_mod' hqA hM
  have hk' : ComputableInPolyTime (fun _ : In => max spec.k 1) encIn encNat := const (max spec.k 1)
  have hbranchGE : ComputableInPolyTime
      (fun p : In =>
        let Λ := spec.layout p.1
        let A := Λ.A spec.D.pairs.length
        let k' := max Λ.k 1
        let r := p.2 - Λ.AUX
        let i := r % A
        let q := r / A
        let famIdx := q / Λ.MAXI
        let inst := q % Λ.MAXI
        if famIdx = 5 then
          (inst / k') % Λ.N + Λ.N * (4 + 8 * ((5 * k' + inst % k') * A + i))
        else
          inst % Λ.N + Λ.N * (5 + 8 * ((famIdx * (Λ.k + 1) + inst / Λ.N) * A + i)))
      encIn encNat :=
    ((decide_eq' hfam (const 5)).ite
      (binary_add' (binary_mod' (binary_div' hinst hk') hN)
        (binary_mul' hN (binary_add' (const 4)
          (binary_mul' (const 8)
            (binary_add' (binary_mul'
              (binary_add' (const (5 * max spec.k 1)) (binary_mod' hinst hk')) hA) hi)))))
      (binary_add' (binary_mod' hinst hN)
        (binary_mul' hN (binary_add' (const 5)
          (binary_mul' (const 8)
            (binary_add' (binary_mul'
              (binary_add' (binary_mul' hfam (const (spec.k + 1))) (binary_div' hinst hN)) hA)
              hi)))))).of_enc_eq fun p =>
      congrArg encNat (by simp only [decide_eq_true_eq]; rfl)
  exact ((binary_lt' hv hAUX).ite hbranchLT hbranchGE).of_enc_eq fun p =>
    congrArg encNat (by simp only [packVar, decide_eq_true_eq])

private theorem computableInPolyTime_packedClauseAt (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2)
      (encProd encBits encNat) (encClause encNat) := by
  open ComputableInPolyTime in
  have hcl := Layout.computableInPolyTime_clauseAt spec.k spec.S spec.D
    (κ := fun x => x.length + spec.κ) (by polytime)
  have hpv := computableInPolyTime_packVar spec
  let encP := encProd encBits encNat
  let encLit := encProd encNat encBool
  have hlit : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × (ℕ × Bool) =>
        (packVar (spec.layout q.1.1) spec.D.pairs.length q.2.1, q.2.2))
      (encProd encP encLit) encLit :=
    (hpv.comp (((fst encBits encNat).comp (fst encP encLit)).prod
      ((fst encNat encBool).comp (snd encP encLit)))).prod
      ((snd encNat encBool).comp (snd encP encLit))
  exact (mapWithInput hcl hlit).of_enc_eq fun p =>
    congrArg (encClause encNat) (by rfl)

private theorem computableInPolyTime_packedAddressBits (spec : PackedSpec) :
    ComputableInPolyTime (fun x => (spec.layout x).addressBits spec.D.pairs.length)
      encBits encUnary :=
  Layout.computableInPolyTime_addressBits spec.k spec.S spec.D.pairs.length (by polytime)

private theorem packedSpec_clause_lt (spec : PackedSpec) (x : List Bool) (i : ℕ) (l : ℕ × Bool)
    (hl : l ∈ packedClauseAt (spec.layout x) spec.D (x[·]?) i) :
    l.1 < 2 ^ packedWidthR (spec.layout x) spec.D.pairs.length := by
  simp only [packedClauseAt, Clause.relabel, List.mem_map] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := hl
  have hval := isValidLayoutVar_of_mem_clauseAt (spec.layout x) spec.D (x[·]?)
    (spec.fits x.length) hl₀
  exact (packVar_low_high_spec (spec.layout x) spec.D.pairs.length hval).2.2

private theorem packedSpec_variableBits_le (spec : PackedSpec) (x : List Bool) :
    packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + 5 * Nat.log 2 (x.length + 2) +
        ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
          (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5) := by
  have h1 := packedWidthR_le_variableBits_add (spec.layout x) spec.D.pairs.length
  have h2 :=
    (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec
      x.length
  dsimp only [PackedSpec.layout] at h1 ⊢
  omega

private noncomputable def PackedSpec.toReduction {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable) :
    PolySuccinctReduction H :=
  { addressBits := fun x => (spec.layout x).addressBits spec.D.pairs.length
    variableBits := fun x => packedWidthR (spec.layout x) spec.D.pairs.length
    clause := fun p => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2
    slack :=
      (Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose +
        (Layout.exists_variableBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose + 5
    addressBits_polyTime := computableInPolyTime_packedAddressBits spec
    variableBits_polyTime := computableInPolyTime_packedWidthR spec
    clause_polyTime := computableInPolyTime_packedClauseAt spec
    length_clause := fun x i => by
      simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
    clause_lt := packedSpec_clause_lt spec
    addressBits_le := fun x =>
      ((Layout.exists_addressBits_le spec.k spec.S spec.κ spec.D.pairs.length).choose_spec
        x.length).trans (by omega)
    variableBits_le := packedSpec_variableBits_le spec
    mem_iff := hH_iff }

/-! ### Part E: Shift-equivariance and `PackedSpec` branching reduction -/

private def gateMapVars (f : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, f g.out, f g.a, f g.b, f g.c⟩

private theorem clause_gateMapVars (f : ℕ → ℕ) (g : Gate) (s : ℕ) :
    (gateMapVars f g).clause s = (g.clause s).relabel f := by
  cases g with | mk op o a b c =>
  cases op <;> unfold Gate.clause gateMapVars Clause.relabel <;>
    simp only [reduceCtorEq, ↓reduceIte] <;>
    split_ifs <;> rfl

/-- Shift the low `τ`-bit field of a non-constant packed variable by `+ t`. -/
private def shiftPacked (N t u : ℕ) : ℕ :=
  let low := u % N
  let high := u / N
  if high % 8 = 0 then u else (t + low) + N * high

private theorem shiftPacked_zero (N t : ℕ) : shiftPacked N t 0 = 0 := by
  simp [shiftPacked]

private theorem shiftPacked_const_one {N : ℕ} (hN : 0 < N) (t : ℕ) :
    shiftPacked N t (N * 8) = N * 8 := by
  unfold shiftPacked
  rw [Nat.mul_div_right 8 hN]
  simp

private theorem shiftPacked_add_mul {N t low high : ℕ} (hN : 0 < N) (hlow : low < N)
    (hne : high % 8 ≠ 0) :
    shiftPacked N t (low + N * high) = (t + low) + N * high := by
  unfold shiftPacked
  rw [Nat.add_comm low, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow,
    Nat.mul_add_div hN, Nat.div_eq_of_lt hlow, add_zero, ite_eq_right hne]

private theorem map_eqGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (eqGadget β₁ tt ps₁).map (gateMapVars f₁) = (eqGadget β₂ tt ps₂).map (gateMapVars f₂) := by
  unfold eqGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (2 * i + 1) (by omega)
  have hprev : f₁ (if i = 0 then tt else β₁ + 2 * i - 1) =
      f₂ (if i = 0 then tt else β₂ + 2 * i - 1) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 2 * i - 1 = β₁ + (2 * i - 1) by omega,
        show β₂ + 2 * i - 1 = β₂ + (2 * i - 1) by omega]
      exact hβ (2 * i - 1) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hβ (2 * i) (by omega), hβ1, hprev]

private theorem map_ltGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ ff : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 5 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (ltGadget β₁ ff ps₁).map (gateMapVars f₁) = (ltGadget β₂ ff ps₂).map (gateMapVars f₂) := by
  unfold ltGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 5) : f₁ (β₁ + 5 * i + k) = f₂ (β₂ + 5 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (5 * i + k) (by omega)
  have hprev : f₁ (if i = 0 then ff else β₁ + 5 * i - 1) =
      f₂ (if i = 0 then ff else β₂ + 5 * i - 1) := by
    split_ifs with hi0
    · exact hff
    · rw [show β₁ + 5 * i - 1 = β₁ + (5 * i - 1) by omega,
        show β₂ + 5 * i - 1 = β₂ + (5 * i - 1) by omega]
      exact hβ (5 * i - 1) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hprev, hβ (5 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega),
    hβ' 3 (by omega), hβ' 4 (by omega)]

private theorem map_addGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt P₁ P₂ Q₁ Q₂ : ℕ}
    {ps₁ ps₂ : List (ℕ × ℕ)} (hlen : ps₁.length = ps₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hP : f₁ P₁ = f₂ P₂) (hQ : f₁ Q₁ = f₂ Q₂)
    (hβ : ∀ i < 9 * ps₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hps : ∀ i < ps₁.length, f₁ (ps₁.getD i (0, 0)).1 = f₂ (ps₂.getD i (0, 0)).1 ∧
      f₁ (ps₁.getD i (0, 0)).2 = f₂ (ps₂.getD i (0, 0)).2) :
    (addGadget β₁ tt P₁ Q₁ ps₁).map (gateMapVars f₁) =
      (addGadget β₂ tt P₂ Q₂ ps₂).map (gateMapVars f₂) := by
  unfold addGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < ps₁.length := hlen ▸ hi
  have hp := hps i hi1
  have hβ' (k : ℕ) (hk : k < 9) : f₁ (β₁ + 9 * i + k) = f₂ (β₂ + 9 * i + k) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (9 * i + k) (by omega)
  have hsub (d : ℕ) (hd : 1 ≤ d) (hd9 : d ≤ 8) :
      f₁ (if i = 0 then tt else β₁ + 9 * i - d) = f₂ (if i = 0 then tt else β₂ + 9 * i - d) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 9 * i - d = β₁ + (9 * i - d) by omega,
        show β₂ + 9 * i - d = β₂ + (9 * i - d) by omega]
      exact hβ (9 * i - d) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hp.1, hp.2, h0, hP, hQ,
    hsub 8 (by omega) (by omega), hsub 5 (by omega) (by omega), hsub 1 (by omega) (by omega),
    hβ (9 * i) (by omega), hβ' 1 (by omega), hβ' 2 (by omega), hβ' 3 (by omega), hβ' 4 (by omega),
    hβ' 5 (by omega), hβ' 6 (by omega), hβ' 7 (by omega), hβ' 8 (by omega)]

private theorem map_matchGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt : ℕ}
    {l₁ l₂ : List (ℕ × Bool)} (hlen : l₁.length = l₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt)
    (hβ : ∀ i < 2 * l₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hl : ∀ i < l₁.length, f₁ (l₁.getD i (0, true)).1 = f₂ (l₂.getD i (0, true)).1 ∧
      (l₁.getD i (0, true)).2 = (l₂.getD i (0, true)).2) :
    (matchGadget β₁ tt l₁).map (gateMapVars f₁) =
      (matchGadget β₂ tt l₂).map (gateMapVars f₂) := by
  unfold matchGadget
  rw [hlen, List.map_flatMap, List.map_flatMap]
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  have hi1 : i < l₁.length := hlen ▸ hi
  have hli := hl i hi1
  have hβ1 : f₁ (β₁ + 2 * i + 1) = f₂ (β₂ + 2 * i + 1) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ (2 * i + 1) (by omega)
  have hprev : f₁ (if i = 0 then tt else β₁ + 2 * i - 1) =
      f₂ (if i = 0 then tt else β₂ + 2 * i - 1) := by
    split_ifs with hi0
    · exact htt
    · rw [show β₁ + 2 * i - 1 = β₁ + (2 * i - 1) by omega,
        show β₂ + 2 * i - 1 = β₂ + (2 * i - 1) by omega]
      exact hβ (2 * i - 1) (by omega)
  have harg : f₁ (if (l₁.getD i (0, true)).2 then (l₁.getD i (0, true)).1 else β₁ + 2 * i) =
      f₂ (if (l₂.getD i (0, true)).2 then (l₂.getD i (0, true)).1 else β₂ + 2 * i) := by
    rw [hli.2]; split_ifs
    · exact hli.1
    · exact hβ (2 * i) (by omega)
  simp only [List.map_cons, List.map_nil, gateMapVars]
  rw [hli.1, h0, hprev, harg, hβ (2 * i) (by omega), hβ1]

private theorem map_tableGadget_gateMapVars {f₁ f₂ : ℕ → ℕ} {β₁ β₂ tt ff w : ℕ}
    {p₁ p₂ : List (List (ℕ × Bool))} (hlen : p₁.length = p₂.length)
    (h0 : f₁ 0 = f₂ 0) (htt : f₁ tt = f₂ tt) (hff : f₁ ff = f₂ ff)
    (hβ : ∀ i < 2 * w * p₁.length + p₁.length, f₁ (β₁ + i) = f₂ (β₂ + i))
    (hp : ∀ r < p₁.length, (p₁.getD r []).length = w ∧ (p₂.getD r []).length = w ∧
      ∀ i < w, f₁ ((p₁.getD r []).getD i (0, true)).1 = f₂ ((p₂.getD r []).getD i (0, true)).1 ∧
        ((p₁.getD r []).getD i (0, true)).2 = ((p₂.getD r []).getD i (0, true)).2) :
    (tableGadget β₁ tt ff w p₁).map (gateMapVars f₁) =
      (tableGadget β₂ tt ff w p₂).map (gateMapVars f₂) := by
  unfold tableGadget
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_map,
    List.map_map, hlen]
  congr 1
  · refine congrArg List.flatten (List.map_congr_left fun r hr => ?_)
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, hri⟩ := hp r hr1
    refine map_matchGadget_gateMapVars (hl1.trans hl2.symm) h0 htt (fun i hi => ?_)
      (fun i hi => hri i (hl1 ▸ hi))
    rw [Nat.add_assoc, Nat.add_assoc]
    have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by
      calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
        _ ≤ 2 * w * p₁.length := Nat.mul_le_mul_left _ hr1
    exact hβ (2 * w * r + i) (by omega)
  · refine List.map_congr_left fun r hr => ?_
    rw [List.mem_range] at hr
    have hr1 : r < p₁.length := hlen ▸ hr
    obtain ⟨hl1, hl2, _⟩ := hp r hr1
    simp only [Function.comp_apply, gateMapVars, ← hlen]
    have h1 : f₁ (β₁ + 2 * w * p₁.length + r) = f₂ (β₂ + 2 * w * p₁.length + r) := by
      rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
    have h2 : f₁ (if r = 0 then ff else β₁ + 2 * w * p₁.length + r - 1) =
        f₂ (if r = 0 then ff else β₂ + 2 * w * p₁.length + r - 1) := by
      split_ifs with hr0
      · exact hff
      · rw [show β₁ + 2 * w * p₁.length + r - 1 = β₁ + (2 * w * p₁.length + r - 1) by omega,
          show β₂ + 2 * w * p₁.length + r - 1 = β₂ + (2 * w * p₁.length + r - 1) by omega]
        exact hβ _ (by omega)
    have h3 : f₁ (matchOut (β₁ + 2 * w * r) tt (p₁.getD r []).length) =
        f₂ (matchOut (β₂ + 2 * w * r) tt (p₂.getD r []).length) := by
      rw [hl1, hl2]; unfold matchOut; split_ifs with hw0
      · exact htt
      · have hmul : 2 * w * r + 2 * w ≤ 2 * w * p₁.length := by
          calc 2 * w * r + 2 * w = 2 * w * (r + 1) := by ring
            _ ≤ 2 * w * p₁.length := Nat.mul_le_mul_left _ hr1
        rw [show β₁ + 2 * w * r + 2 * w - 1 = β₁ + (2 * w * r + 2 * w - 1) by omega,
          show β₂ + 2 * w * r + 2 * w - 1 = β₂ + (2 * w * r + 2 * w - 1) by omega]
        exact hβ _ (by omega)
    rw [h0, h1, h2, h3]

/-- Block clause index in `Layout.clauseAt` for `fam ≠ .switch`. -/
private def blockClauseIdx (Λ : Layout) (R : ℕ) (fam : Family) (inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((fam.index * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

private theorem clauseAt_blockClauseIdx (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {fam : Family} (hfam : fam ≠ .switch) {inst gIdx s : ℕ}
    (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4) :
    Λ.clauseAt D X (blockClauseIdx Λ D.pairs.length fam inst gIdx s) =
      if gIdx < (Λ.famGates D X fam inst).length then
        ((Λ.famGates D X fam inst).getD gIdx default).clause s
      else Layout.tautClause := by
  have hM := Λ.count_le_MAXI hfam
  have h4d : (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) * 4 + s) / 4 =
      (fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx := by omega
  have h4m : (((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) * 4 + s) % 4 = s := by
    omega
  have hGd : ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) / Λ.G D.pairs.length =
      fam.index * Λ.MAXI + inst := by
    rw [Nat.mul_comm _ (Λ.G D.pairs.length), Nat.mul_add_div (by unfold Layout.G; omega),
      Nat.div_eq_of_lt hg, add_zero]
  have hGm : ((fam.index * Λ.MAXI + inst) * Λ.G D.pairs.length + gIdx) % Λ.G D.pairs.length =
      gIdx := by
    rw [Nat.mul_comm _ (Λ.G D.pairs.length), Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  have hId : (fam.index * Λ.MAXI + inst) / Λ.MAXI = fam.index := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_div (layout_MAXI_pos Λ),
      Nat.div_eq_of_lt (by omega), add_zero]
  have hIm : (fam.index * Λ.MAXI + inst) % Λ.MAXI = inst := by
    rw [Nat.mul_comm fam.index, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold blockClauseIdx Layout.clauseAt
  rw [Λ.countAt_index .switch, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold Layout.blockClause
  rw [h4d, h4m, hGd, hGm, hId, hIm, Λ.countAt_index fam, Λ.famGatesAt_index]
  simp only [hinst, true_and]

private theorem packedClauseAt_eq_relabel_of_gateMapVars (Λ : Layout) (D : MachineData)
    (X₁ X₂ : ℕ → Option Bool) {fam : Family} (hfam : fam ≠ .switch)
    {inst₁ inst₂ gIdx s t : ℕ} (hinst₁ : inst₁ < Λ.count fam) (hinst₂ : inst₂ < Λ.count fam)
    (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (hmap : (Λ.famGates D X₁ fam inst₁).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D X₂ fam inst₂).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v)))) :
    packedClauseAt Λ D X₁ (blockClauseIdx Λ D.pairs.length fam inst₁ gIdx s) =
      (packedClauseAt Λ D X₂ (blockClauseIdx Λ D.pairs.length fam inst₂ gIdx s)).relabel
        (shiftPacked Λ.N t) := by
  have hlen : (Λ.famGates D X₁ fam inst₁).length = (Λ.famGates D X₂ fam inst₂).length := by
    have := congrArg List.length hmap
    simpa only [List.length_map] using this
  unfold packedClauseAt
  rw [clauseAt_blockClauseIdx Λ D X₁ hfam hinst₁ hg hs,
    clauseAt_blockClauseIdx Λ D X₂ hfam hinst₂ hg hs, hlen]
  split_ifs with hlt
  · have hget : gateMapVars (packVar Λ D.pairs.length)
        ((Λ.famGates D X₁ fam inst₁).getD gIdx default) =
      gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))
        ((Λ.famGates D X₂ fam inst₂).getD gIdx default) := by
      have heq := congrArg (fun l => l[gIdx]?) hmap
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (hlt.trans_eq hlen.symm), List.getElem?_eq_getElem hlt] at heq
      have h1' : (Λ.famGates D X₁ fam inst₁).getD gIdx default =
          (Λ.famGates D X₁ fam inst₁)[gIdx]'(hlt.trans_eq hlen.symm) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt.trans_eq hlen.symm),
          Option.getD_some]
      have h2' : (Λ.famGates D X₂ fam inst₂).getD gIdx default =
          (Λ.famGates D X₂ fam inst₂)[gIdx]'hlt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [h1', h2']
      exact Option.some.inj (by simpa only [Option.map_some] using heq)
    have hcl := congrArg (fun g => g.clause s) hget
    rw [clause_gateMapVars, clause_gateMapVars] at hcl
    rw [hcl]
    simp only [Clause.relabel, List.map_map]
    rfl
  · simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
      packVar_zero, shiftPacked_zero, id_eq]

private theorem famGates_step_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N - 1) :
    (Λ.famGates D X .step t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .step 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hC := Λ.C_le_RB
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have h1 : packVar Λ R 1 = shiftPacked Λ.N t (packVar Λ R 1) := by
    rw [packVar_one, shiftPacked_const_one hN0]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .step t 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .step 0 0 + i)) := by
    have hv1 : Λ.vAux R .step t 0 + i = Λ.vAux R .step t i := by unfold Layout.vAux; omega
    have hv2 : Λ.vAux R .step 0 0 + i = Λ.vAux R .step 0 i := by unfold Layout.vAux; omega
    rw [hv1, hv2, packVar_vAux_ne_workMove Λ R (by decide) (by decide) ht hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) (by change 0 < Λ.N - 1; omega) hi]
    rw [Nat.mod_eq_of_lt (by omega : t < Λ.N), Nat.div_eq_of_lt (by omega : t < Λ.N),
      Nat.zero_mod, Nat.zero_div, shiftPacked_add_mul hN0 hN0 (by omega)]
    simp only [Nat.add_zero]
  have hrec0 (f : ℕ) (hf : f < Λ.RB) :
      packVar Λ R (Λ.vRec t f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec 0 f)) := by
    rw [packVar_vRec Λ R (by omega) hf, packVar_vRec Λ R hN0 hf,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  have hrec1 (f : ℕ) (hf : f < Λ.RB) :
      packVar Λ R (Λ.vRec (t + 1) f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec 1 f)) := by
    rw [packVar_vRec Λ R (by omega) hf, packVar_vRec Λ R (by omega) hf,
      shiftPacked_add_mul hN0 (by omega) (by omega)]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · have hlen : (Λ.stepPats D t).length = (Λ.stepPats D 0).length := by simp [Layout.stepPats]
    have hplen : (Λ.stepPats D t).length = R := by simp [Layout.stepPats, R]
    have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
    refine map_tableGadget_gateMapVars hlen h0 h0 h1
      (fun i hi => hβ i (by rw [hplen, hmul] at hi; omega))
      fun r hr => ?_
    have hrD : r < D.pairs.length := by simpa [Layout.stepPats] using hr
    have hget (m : ℕ) : (Λ.stepPats D m).getD r [] = (List.range (2 * Λ.C)).map fun i =>
        (if i < Λ.C then Λ.vRec m i else Λ.vRec (m + 1) (i - Λ.C),
          (D.pairs[r]'hrD).getD i false) := by
      rw [List.getD_eq_getElem?_getD, Layout.stepPats, List.getElem?_map,
        List.getElem?_eq_getElem hrD, Option.map_some, Option.getD_some]
    rw [hget t, hget 0]
    refine ⟨by simp, by simp, fun i hi => ?_⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some, and_true]
    split_ifs with hiC
    · exact hrec0 i (by omega)
    · exact hrec1 (i - Λ.C) (by omega)
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.stepPats, List.length_map]
    have hout : packVar Λ R (tableOut (Λ.vAux R .step t 0) Layout.vFF (2 * Λ.C) R) =
        shiftPacked Λ.N t (packVar Λ R (tableOut (Λ.vAux R .step 0 0) Layout.vFF (2 * Λ.C) R)) := by
      unfold tableOut; split_ifs with hR0
      · exact h1
      · have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
        rw [show Λ.vAux R .step t 0 + 2 * (2 * Λ.C) * R + R - 1 =
            Λ.vAux R .step t 0 + (2 * (2 * Λ.C) * R + R - 1) by omega,
          show Λ.vAux R .step 0 0 + 2 * (2 * Λ.C) * R + R - 1 =
            Λ.vAux R .step 0 0 + (2 * (2 * Λ.C) * R + R - 1) by omega]
        exact hβ _ (by omega)
    rw [← h0, hout]

private theorem famGates_inSym_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t : ℕ} (ht : t < Λ.N) (hXt : X t = none) :
    (Λ.famGates D X .inSym t).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .inSym 0).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN0 := layout_N_pos Λ
  have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .inSym t 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .inSym 0 0 + i)) := by
    have hv1 : Λ.vAux R .inSym t 0 + i = Λ.vAux R .inSym t i := by unfold Layout.vAux; omega
    have hv2 : Λ.vAux R .inSym 0 0 + i = Λ.vAux R .inSym 0 i := by unfold Layout.vAux; omega
    rw [hv1, hv2, packVar_vAux_ne_workMove Λ R (by decide) (by decide) ht hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hN0 hi]
    rw [Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht, Nat.zero_mod, Nat.zero_div,
      shiftPacked_add_mul hN0 hN0 (by omega)]
    simp only [Nat.add_zero]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append]
  congr 1
  · refine map_matchGadget_gateMapVars (by simp [Layout.inSymLits]) h0 h0
      (fun i hi => hβ i (by simp [Layout.inSymLits] at hi; omega)) fun i hi => ?_
    have hi2 : i < 2 := by simpa [Layout.inSymLits] using hi
    simp only [Layout.inSymLits, Layout.fieldLits, Layout.length_two, hXt,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi2,
      Option.map_some, Option.getD_some, and_true]
    rw [packVar_vRec Λ R ht (by omega), packVar_vRec Λ R hN0 (by omega),
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  · simp only [List.map_cons, List.map_nil, gateMapVars, Layout.inSymLits,
      Layout.length_fieldLits, Layout.length_two]
    have hout : packVar Λ R (matchOut (Λ.vAux R .inSym t 0) Layout.vTT 2) =
        shiftPacked Λ.N t (packVar Λ R (matchOut (Λ.vAux R .inSym 0 0) Layout.vTT 2)) := by
      unfold matchOut; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [show Λ.vAux R .inSym t 0 + 2 * 2 - 1 = Λ.vAux R .inSym t 0 + 3 by omega,
        show Λ.vAux R .inSym 0 0 + 2 * 2 - 1 = Λ.vAux R .inSym 0 0 + 3 by omega]
      exact hβ 3 (by omega)
    rw [← h0, hout]

private theorem famGates_workMove_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .workMove (t * Λ.k + j)).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .workMove j).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hk_pos : 0 < Λ.k := by omega
  have hC := Λ.C_le_RB
  have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have hdiv : (t * Λ.k + j) / Λ.k = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (t * Λ.k + j) % Λ.k = j := by
    rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hdiv0 : j / Λ.k = 0 := Nat.div_eq_of_lt hj
  have hmod0 : j % Λ.k = j := Nat.mod_eq_of_lt hj
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .workMove (t * Λ.k + j) 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .workMove j 0 + i)) := by
    have hv1 : Λ.vAux R .workMove (t * Λ.k + j) 0 + i = Λ.vAux R .workMove (t * Λ.k + j) i := by
      unfold Layout.vAux; omega
    have hv2 : Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i := by
      unfold Layout.vAux; simp
    rw [hv1, hv2, packVar_vAux_workMove Λ R ht hj hi,
      packVar_vAux_workMove Λ R (by omega) hj hi,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  have hrec0 (f : ℕ) (hf : f < Λ.RB) :
      packVar Λ R (Λ.vRec t f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec 0 f)) := by
    rw [packVar_vRec Λ R (by omega) hf, packVar_vRec Λ R hN0 hf,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  have hrec1 (f : ℕ) (hf : f < Λ.RB) :
      packVar Λ R (Λ.vRec (t + 1) f) = shiftPacked Λ.N t (packVar Λ R (Λ.vRec 1 f)) := by
    rw [packVar_vRec Λ R (by omega) hf, packVar_vRec Λ R (by omega) hf,
      shiftPacked_add_mul hN0 (by omega) (by omega)]
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [List.map_append, List.map_append, hdiv, hmod, hdiv0, hmod0]
  congr 1
  · refine map_addGadget_gateMapVars (by simp [Layout.posPairs]) h0 h0
      (hrec0 _ (by omega)) (hrec0 _ (by omega))
      (fun i hi => hβ i (by simp [Layout.posPairs] at hi; omega)) fun i hi => ?_
    have hiW : i < Λ.W := by simpa [Layout.posPairs] using hi
    simp only [Layout.posPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hiW, Option.map_some, Option.getD_some]
    exact ⟨hrec0 _ (by omega), hrec1 _ (by omega)⟩
  · simp only [List.map_cons, List.map_nil, gateMapVars]
    have hout : packVar Λ R (addOut (Λ.vAux R .workMove (t * Λ.k + j) 0) Layout.vTT Λ.W) =
        shiftPacked Λ.N t (packVar Λ R (addOut (Λ.vAux R .workMove j 0) Layout.vTT Λ.W)) := by
      unfold addOut; split_ifs with hW0
      · exact h0
      · rw [show Λ.vAux R .workMove (t * Λ.k + j) 0 + 9 * Λ.W - 1 =
            Λ.vAux R .workMove (t * Λ.k + j) 0 + (9 * Λ.W - 1) by omega,
          show Λ.vAux R .workMove j 0 + 9 * Λ.W - 1 =
            Λ.vAux R .workMove j 0 + (9 * Λ.W - 1) by omega]
        exact hβ _ (by omega)
    rw [← h0, hout]

private theorem famGates_sorted_succ_shift (Λ : Layout) (D : MachineData) (X : ℕ → Option Bool)
    {t j : ℕ} (ht : t < Λ.N - 1) (hj : j < Λ.k) :
    (Λ.famGates D X .sorted (j * Λ.N + (t + 1))).map (gateMapVars (packVar Λ D.pairs.length)) =
      (Λ.famGates D (fun _ => none) .sorted (j * Λ.N + 1)).map
        (gateMapVars (fun v => shiftPacked Λ.N t (packVar Λ D.pairs.length v))) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hL0 := layout_L_pos Λ
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have h0 : packVar Λ R 0 = shiftPacked Λ.N t (packVar Λ R 0) := by
    rw [packVar_zero, shiftPacked_zero]
  have h1 : packVar Λ R 1 = shiftPacked Λ.N t (packVar Λ R 1) := by
    rw [packVar_one, shiftPacked_const_one hN0]
  have hdiv_t : (j * Λ.N + (t + 1)) / Λ.N = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod_t : (j * Λ.N + (t + 1)) % Λ.N = t + 1 := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv_1 : (j * Λ.N + 1) / Λ.N = j := by
    rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod_1 : (j * Λ.N + 1) % Λ.N = 1 := by
    rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hinst_t : j * Λ.N + (t + 1) < Λ.count .sorted := by
    change j * Λ.N + (t + 1) < Λ.k * Λ.N
    exact mul_add_lt_mul' hj (by omega)
  have hinst_1 : j * Λ.N + 1 < Λ.count .sorted := by
    change j * Λ.N + 1 < Λ.k * Λ.N
    exact mul_add_lt_mul' hj (by omega)
  have hβ (i : ℕ) (hi : i < Λ.A R) :
      packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + i) =
        shiftPacked Λ.N t (packVar Λ R (Λ.vAux R .sorted (j * Λ.N + 1) 0 + i)) := by
    have hv1 : Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + i =
        Λ.vAux R .sorted (j * Λ.N + (t + 1)) i := by unfold Layout.vAux; omega
    have hv2 : Λ.vAux R .sorted (j * Λ.N + 1) 0 + i =
        Λ.vAux R .sorted (j * Λ.N + 1) i := by unfold Layout.vAux; omega
    rw [hv1, hv2, packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst_t hi,
      packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst_1 hi,
      hmod_t, hdiv_t, hmod_1, hdiv_1, shiftPacked_add_mul hN0 (by omega) (by omega)]
  have harr0 (b : ℕ) (hb : b < Λ.P) :
      packVar Λ R (Λ.arrAt j Λ.L t b) = shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L 0 b)) := by
    unfold Layout.arrAt
    simp only [Nat.ne_of_gt hL0, ↓reduceIte]
    rw [packVar_vArr Λ R hj (by omega) (by omega) hb, packVar_vArr Λ R hj (by omega) hN0 hb,
      shiftPacked_add_mul hN0 hN0 (by omega), Nat.add_zero]
  have harr1 (b : ℕ) (hb : b < Λ.P) :
      packVar Λ R (Λ.arrAt j Λ.L (t + 1) b) =
        shiftPacked Λ.N t (packVar Λ R (Λ.arrAt j Λ.L 1 b)) := by
    unfold Layout.arrAt
    simp only [Nat.ne_of_gt hL0, ↓reduceIte]
    rw [packVar_vArr Λ R hj (by omega) (by omega) hb, packVar_vArr Λ R hj (by omega) (by omega) hb,
      shiftPacked_add_mul hN0 (by omega) (by omega)]
  have hx0 : packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W)) := by
    rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
  have hx1 : packVar Λ R (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1) =
      shiftPacked Λ.N t (packVar Λ R
        (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W + 1)) := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega)
  unfold Layout.famGates Layout.famDefs Layout.famCons
  rw [hmod_t, hdiv_t, hmod_1, hdiv_1]
  simp only [Nat.succ_ne_zero, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
    List.map_append]
  congr 1
  · congr 1
    · congr 1
      · refine map_ltGadget_gateMapVars (by simp [Layout.keyPairs]) h0 h1
          (fun i hi => hβ i (by simp [Layout.keyPairs] at hi; omega)) fun i hi => ?_
        have hiK : i < Λ.τ + Λ.W := by simpa [Layout.keyPairs] using hi
        simp only [Layout.keyPairs, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hiK, Option.map_some, Option.getD_some, Nat.add_sub_cancel,
          Nat.sub_self]
        exact ⟨harr0 i (by omega), harr1 i (by omega)⟩
      · refine map_eqGadget_gateMapVars (by simp [Layout.samePairs]) h0 h0
          (fun i hi => by
            rw [Nat.add_assoc, Nat.add_assoc]
            exact hβ _ (by simp [Layout.samePairs] at hi; omega)) fun i hi => ?_
        have hiW : i < Λ.W := by simpa [Layout.samePairs] using hi
        simp only [Layout.samePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hiW, Option.map_some, Option.getD_some, Nat.add_sub_cancel,
          Nat.sub_self]
        exact ⟨harr0 _ (by omega), harr1 _ (by omega)⟩
    · simp only [List.map_cons, List.map_nil, gateMapVars]
      rw [← h0, hx0, hx1, harr1 (Λ.τ + Λ.W) (by omega), harr0 (Λ.τ + Λ.W + 2) (by omega),
        harr1 (Λ.τ + Λ.W + 1) (by omega), harr0 (Λ.τ + Λ.W + 3) (by omega)]
  · have hltO : packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0) Layout.vFF
        (Λ.τ + Λ.W)) =
      shiftPacked Λ.N t (packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF
        (Λ.τ + Λ.W))) := by
      unfold ltOut; split_ifs with hm
      · exact h1
      · rw [show Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) - 1 =
            Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega,
          show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) - 1 =
            Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
        exact hβ _ (by omega)
    have heqO : packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W))
        Layout.vTT Λ.W) =
      shiftPacked Λ.N t (packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
        Layout.vTT Λ.W)) := by
      unfold eqOut; split_ifs with hm
      · exact h0
      · rw [show Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
            Λ.vAux R .sorted (j * Λ.N + (t + 1)) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega,
          show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
            Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
        exact hβ _ (by omega)
    simp only [List.map_cons, List.map_nil, gateMapVars]
    rw [← h0, hltO, heqO, hx0, hx1, harr1 (Λ.τ + Λ.W) (by omega), harr1 (Λ.τ + Λ.W + 1) (by omega)]

/-- Every variable in the base template of `.step` (`t = 0`), `.inSym` (`t = 0`),
`.workMove` (`j`), or `.sorted` (`j * N + 1`) has `packVar % Λ.N ≤ 1` (and `= 0` for `.inSym`). -/
private theorem packed_low_le_one_of_template (Λ : Layout) (D : MachineData) (_hD : D.Fits Λ)
    {fam : Family} {inst₀ gIdx s : ℕ} (hg : gIdx < Λ.G D.pairs.length) (hs : s < 4)
    (htempl : (fam = .step ∧ inst₀ = 0) ∨ (fam = .inSym ∧ inst₀ = 0) ∨
      (∃ j < Λ.k, fam = .workMove ∧ inst₀ = j) ∨
      (∃ j < Λ.k, fam = .sorted ∧ inst₀ = j * Λ.N + 1))
    {l : ℕ × Bool}
    (hl : l ∈ packedClauseAt Λ D (fun _ => none)
      (blockClauseIdx Λ D.pairs.length fam inst₀ gIdx s)) :
    l.1 % Λ.N ≤ 1 ∧ (fam = .inSym → l.1 % Λ.N = 0) := by
  set R := D.pairs.length
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hL0 := layout_L_pos Λ
  have hC := Λ.C_le_RB
  have hS : Λ.S + 8 ≤ Λ.C := by unfold Layout.C; omega
  have hP_def : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hA_def : Λ.A R = 2 * (Λ.S + Λ.k * Λ.W + 2) + 4 * Λ.C * R + R + 4 + 9 * Λ.W +
      5 * (Λ.τ + Λ.W) + 2 * Λ.W + 4 := rfl
  have hmod_add (low high : ℕ) (hlow : low < Λ.N) : (low + Λ.N * high) % Λ.N = low := by
    rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
  have hlow0 : packVar Λ R 0 % Λ.N = 0 := by rw [packVar_zero]; simp
  have hlow1 : packVar Λ R 1 % Λ.N = 0 := by rw [packVar_one, Nat.mul_mod_right]
  have hsw : fam ≠ .switch := by
    rcases htempl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> decide
  have hinst : inst₀ < Λ.count fam := by
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, hinst0⟩ | ⟨j, hj, rfl, hinst0⟩
    · change 0 < Λ.N - 1; omega
    · change 0 < Λ.N; omega
    · rw [hinst0]; change j < (Λ.N - 1) * Λ.k
      exact hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    · rw [hinst0]; change j * Λ.N + 1 < Λ.k * Λ.N
      exact mul_add_lt_mul' hj (by omega)
  unfold packedClauseAt at hl
  rw [clauseAt_blockClauseIdx Λ D _ hsw hinst hg hs] at hl
  split_ifs at hl with hlt
  · simp only [Clause.relabel, List.mem_map] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := hl
    dsimp only [Prod.map]
    have hg_mem := List.getD_mem default hlt
    generalize (Λ.famGates D (fun _ => none) fam inst₀).getD gIdx default = g at hl₀ hg_mem
    suffices hgate : GateVarsValid
        (fun v => packVar Λ R v % Λ.N ≤ 1 ∧ (fam = .inSym → packVar Λ R v % Λ.N = 0)) g by
      rcases fst_mem_gateClause hl₀ with h | h | h | h <;> rw [h]
      · exact hgate.1
      · exact hgate.2.1
      · exact hgate.2.2.1
      · exact hgate.2.2.2
    rcases htempl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, hfam, hinst0⟩ | ⟨j, hj, hfam, hinst0⟩
    · have h0 : packVar Λ R 0 % Λ.N ≤ 1 ∧ (Family.step = .inSym → packVar Λ R 0 % Λ.N = 0) :=
        ⟨by omega, fun h => nomatch h⟩
      have h1 : packVar Λ R 1 % Λ.N ≤ 1 ∧ (Family.step = .inSym → packVar Λ R 1 % Λ.N = 0) :=
        ⟨by omega, fun h => nomatch h⟩
      have hβ (i : ℕ) (hi : i < Λ.A R) :
          packVar Λ R (Λ.vAux R .step 0 0 + i) % Λ.N ≤ 1 ∧
            (Family.step = .inSym → packVar Λ R (Λ.vAux R .step 0 0 + i) % Λ.N = 0) := by
        rw [show Λ.vAux R .step 0 0 + i = Λ.vAux R .step 0 i by unfold Layout.vAux; omega,
          packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, Nat.zero_mod,
          hmod_add _ _ hN0]
        exact ⟨by omega, fun h => nomatch h⟩
      unfold Layout.famGates Layout.famDefs Layout.famCons at hg_mem
      rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
      · refine gateVarsValid_tableGadget h0 h0 h1 (fun π hπ => ?_)
          (fun i hi => hβ i (by
            have hplen : (Λ.stepPats D 0).length = R := by simp [Layout.stepPats, R]
            have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
            rw [hplen, hmul] at hi; omega)) g hg_mem
        simp only [Layout.stepPats, List.mem_map] at hπ
        obtain ⟨bs, -, rfl⟩ := hπ
        refine ⟨by simp, fun l' hl' => ?_⟩
        simp only [List.mem_map, List.mem_range] at hl'
        obtain ⟨i, hi, rfl⟩ := hl'
        dsimp only
        split_ifs with hiC
        · rw [packVar_vRec Λ R hN0 (by omega), hmod_add _ _ hN0]
          exact ⟨by omega, fun h => nomatch h⟩
        · rw [packVar_vRec Λ R (by omega) (by omega), hmod_add _ _ (by omega)]
          exact ⟨by omega, fun h => nomatch h⟩
      · simp only [List.mem_singleton] at hg_mem; subst hg_mem
        refine ⟨h0, ?_, h0, h0⟩
        unfold tableOut; split_ifs with hR0
        · exact ⟨h1.1, fun h => h.elim⟩
        · have hplen : (Λ.stepPats D 0).length = R := by simp [Layout.stepPats, R]
          have hmul : 2 * (2 * Λ.C) * R = 4 * Λ.C * R := by ring
          change packVar Λ R (Λ.vAux R .step 0 0 + 2 * (2 * Λ.C) * (Λ.stepPats D 0).length +
            (Λ.stepPats D 0).length - 1) % Λ.N ≤ 1 ∧ _
          rw [show Λ.vAux R .step 0 0 + 2 * (2 * Λ.C) * (Λ.stepPats D 0).length +
              (Λ.stepPats D 0).length - 1 =
            Λ.vAux R .step 0 0 + (2 * (2 * Λ.C) * (Λ.stepPats D 0).length +
              (Λ.stepPats D 0).length - 1) by omega]
          exact ⟨(hβ _ (by rw [hplen, hmul]; omega)).1, fun h => h.elim⟩
    · have h0 : packVar Λ R 0 % Λ.N ≤ 1 ∧ (Family.inSym = .inSym → packVar Λ R 0 % Λ.N = 0) :=
        ⟨by omega, fun _ => hlow0⟩
      have hβ (i : ℕ) (hi : i < Λ.A R) :
          packVar Λ R (Λ.vAux R .inSym 0 0 + i) % Λ.N ≤ 1 ∧
            (Family.inSym = .inSym → packVar Λ R (Λ.vAux R .inSym 0 0 + i) % Λ.N = 0) := by
        rw [show Λ.vAux R .inSym 0 0 + i = Λ.vAux R .inSym 0 i by unfold Layout.vAux; omega,
          packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, Nat.zero_mod,
          hmod_add _ _ hN0]
        exact ⟨by omega, fun _ => rfl⟩
      unfold Layout.famGates Layout.famDefs Layout.famCons at hg_mem
      rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
      · refine gateVarsValid_matchGadget h0 h0 (fun l' hl' => ?_)
          (fun i hi => hβ i (by simp [Layout.inSymLits] at hi; omega)) g hg_mem
        simp only [Layout.inSymLits, Layout.fieldLits, List.mem_map, List.mem_range,
          Layout.length_two] at hl'
        obtain ⟨i, hi, rfl⟩ := hl'
        rw [packVar_vRec Λ R hN0 (by omega), hmod_add _ _ hN0]
        exact ⟨by omega, fun _ => rfl⟩
      · simp only [List.mem_singleton] at hg_mem; subst hg_mem
        refine ⟨h0, ?_, h0, h0⟩
        simp only [Layout.inSymLits, Layout.length_fieldLits, Layout.length_two]
        unfold matchOut; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [show Λ.vAux R .inSym 0 0 + 2 * 2 - 1 = Λ.vAux R .inSym 0 0 + 3 by omega]
        exact ⟨(hβ 3 (by omega)).1, fun _ => (hβ 3 (by omega)).2 rfl⟩
    · subst hfam; rw [hinst0] at hinst hg_mem
      have h0 : packVar Λ R 0 % Λ.N ≤ 1 ∧ (Family.workMove = .inSym → packVar Λ R 0 % Λ.N = 0) :=
        ⟨by omega, fun h => nomatch h⟩
      have hk_pos : 0 < Λ.k := by omega
      have hdiv0 : j / Λ.k = 0 := Nat.div_eq_of_lt hj
      have hmod0 : j % Λ.k = j := Nat.mod_eq_of_lt hj
      have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
      have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
        have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
        unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
      have hβ (i : ℕ) (hi : i < Λ.A R) :
          packVar Λ R (Λ.vAux R .workMove j 0 + i) % Λ.N ≤ 1 ∧
            (Family.workMove = .inSym → packVar Λ R (Λ.vAux R .workMove j 0 + i) % Λ.N = 0) := by
        rw [show Λ.vAux R .workMove j 0 + i = Λ.vAux R .workMove (0 * Λ.k + j) i by
            unfold Layout.vAux; simp,
          packVar_vAux_workMove Λ R (by omega) hj hi, hmod_add _ _ hN0]
        exact ⟨by omega, fun h => nomatch h⟩
      unfold Layout.famGates Layout.famDefs Layout.famCons at hg_mem
      rw [hdiv0, hmod0] at hg_mem
      rcases List.mem_append.mp hg_mem with hg_mem | hg_mem
      · refine gateVarsValid_addGadget h0 h0
          (by rw [packVar_vRec Λ R hN0 (by omega), hmod_add _ _ hN0]
              exact ⟨by omega, fun h => nomatch h⟩)
          (by rw [packVar_vRec Λ R hN0 (by omega), hmod_add _ _ hN0]
              exact ⟨by omega, fun h => nomatch h⟩)
          (fun p hp => ?_) (fun i hi => hβ i (by simp [Layout.posPairs] at hi; omega)) g hg_mem
        simp only [Layout.posPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        rw [packVar_vRec Λ R hN0 (by omega), hmod_add _ _ hN0,
          packVar_vRec Λ R (by omega) (by omega), hmod_add _ _ (by omega)]
        exact ⟨⟨by omega, fun h => nomatch h⟩, ⟨by omega, fun h => nomatch h⟩⟩
      · simp only [List.mem_singleton] at hg_mem; subst hg_mem
        refine ⟨h0, ?_, h0, h0⟩
        unfold addOut; split_ifs with hW0
        · exact ⟨h0.1, fun h => h.elim⟩
        · change packVar Λ R (Λ.vAux R .workMove j 0 + 9 * Λ.W - 1) % Λ.N ≤ 1 ∧ _
          rw [show Λ.vAux R .workMove j 0 + 9 * Λ.W - 1 =
            Λ.vAux R .workMove j 0 + (9 * Λ.W - 1) by omega]
          exact ⟨(hβ _ (by omega)).1, fun h => h.elim⟩
    · subst hfam; rw [hinst0] at hinst hg_mem
      have h0 : packVar Λ R 0 % Λ.N ≤ 1 ∧ (Family.sorted = .inSym → packVar Λ R 0 % Λ.N = 0) :=
        ⟨by omega, fun h => nomatch h⟩
      have h1 : packVar Λ R 1 % Λ.N ≤ 1 ∧ (Family.sorted = .inSym → packVar Λ R 1 % Λ.N = 0) :=
        ⟨by omega, fun h => nomatch h⟩
      have hdiv1 : (j * Λ.N + 1) / Λ.N = j := by
        rw [Nat.mul_comm j, Nat.mul_add_div hN0, Nat.div_eq_of_lt (by omega), add_zero]
      have hmod1 : (j * Λ.N + 1) % Λ.N = 1 := by
        rw [Nat.mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hβ (i : ℕ) (hi : i < Λ.A R) :
          packVar Λ R (Λ.vAux R .sorted (j * Λ.N + 1) 0 + i) % Λ.N ≤ 1 ∧
            (Family.sorted = .inSym →
              packVar Λ R (Λ.vAux R .sorted (j * Λ.N + 1) 0 + i) % Λ.N = 0) := by
        rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + i = Λ.vAux R .sorted (j * Λ.N + 1) i by
            unfold Layout.vAux; omega,
          packVar_vAux_ne_workMove Λ R (by decide) (by decide) hinst hi, hmod1,
          hmod_add _ _ (by omega)]
        exact ⟨by omega, fun h => nomatch h⟩
      have harr (w b : ℕ) (hw : w ≤ 1) (hb : b < Λ.P) :
          packVar Λ R (Λ.arrAt j Λ.L w b) % Λ.N ≤ 1 ∧
            (Family.sorted = .inSym → packVar Λ R (Λ.arrAt j Λ.L w b) % Λ.N = 0) := by
        unfold Layout.arrAt; simp only [Nat.ne_of_gt hL0, ↓reduceIte]
        rw [packVar_vArr Λ R hj (by omega) (by omega) hb, hmod_add _ _ (by omega)]
        exact ⟨hw, fun h => nomatch h⟩
      unfold Layout.famGates Layout.famDefs Layout.famCons at hg_mem
      rw [hmod1, hdiv1] at hg_mem
      simp only [one_ne_zero, ↓reduceIte, List.mem_append, Nat.sub_self] at hg_mem
      rcases hg_mem with ((hg_mem | hg_mem) | hg_mem) | hg_mem
      · refine gateVarsValid_ltGadget h0 h1 (fun p hp => ?_)
          (fun i hi => hβ i (by simp [Layout.keyPairs] at hi; omega)) g hg_mem
        simp only [Layout.keyPairs, List.mem_map, List.mem_range, Nat.sub_self] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        exact ⟨harr 0 b (by omega) (by omega), harr 1 b le_rfl (by omega)⟩
      · refine gateVarsValid_eqGadget h0 h0 (fun p hp => ?_)
          (fun i hi => by
            rw [Nat.add_assoc]; exact hβ _ (by simp [Layout.samePairs] at hi; omega)) g hg_mem
        simp only [Layout.samePairs, List.mem_map, List.mem_range, Nat.sub_self] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        exact ⟨harr 0 _ (by omega) (by omega), harr 1 _ le_rfl (by omega)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_mem
        rcases hg_mem with rfl | rfl
        · exact ⟨by dsimp only; rw [Nat.add_assoc]; exact hβ _ (by omega),
            harr 1 _ le_rfl (by omega), harr 0 _ (by omega) (by omega), h0⟩
        · exact ⟨by dsimp only; rw [Nat.add_assoc, Nat.add_assoc]; exact hβ _ (by omega),
            harr 1 _ le_rfl (by omega), harr 0 _ (by omega) (by omega), h0⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg_mem
        have hltO : packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF
              (Λ.τ + Λ.W)) % Λ.N ≤ 1 ∧
            (Family.sorted = .inSym →
              packVar Λ R (ltOut (Λ.vAux R .sorted (j * Λ.N + 1) 0) Layout.vFF
                (Λ.τ + Λ.W)) % Λ.N = 0) := by
          unfold ltOut; split_ifs with hm
          · exact ⟨h1.1, fun h => nomatch h⟩
          · rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) - 1 =
              Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) - 1) by omega]
            exact ⟨(hβ (5 * (Λ.τ + Λ.W) - 1) (by omega)).1, fun h => nomatch h⟩
        have heqO : packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
              Layout.vTT Λ.W) % Λ.N ≤ 1 ∧
            (Family.sorted = .inSym →
              packVar Λ R (eqOut (Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W))
                Layout.vTT Λ.W) % Λ.N = 0) := by
          unfold eqOut; split_ifs with hm
          · exact ⟨h0.1, fun h => nomatch h⟩
          · rw [show Λ.vAux R .sorted (j * Λ.N + 1) 0 + 5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1 =
              Λ.vAux R .sorted (j * Λ.N + 1) 0 + (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) by omega]
            exact ⟨(hβ (5 * (Λ.τ + Λ.W) + 2 * Λ.W - 1) (by omega)).1, fun h => nomatch h⟩
        rcases hg_mem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨h0.1, fun h => nomatch h⟩, ⟨hltO.1, fun h => nomatch h⟩,
            ⟨h0.1, fun h => nomatch h⟩, ⟨h0.1, fun h => nomatch h⟩⟩
        · exact ⟨⟨h0.1, fun h => nomatch h⟩, ⟨heqO.1, fun h => nomatch h⟩,
            ⟨by dsimp only; rw [Nat.add_assoc]; exact (hβ _ (by omega)).1, fun h => nomatch h⟩,
            ⟨h0.1, fun h => nomatch h⟩⟩
        · exact ⟨⟨h0.1, fun h => nomatch h⟩, ⟨heqO.1, fun h => nomatch h⟩,
            ⟨by dsimp only; rw [Nat.add_assoc, Nat.add_assoc]; exact (hβ _ (by omega)).1,
              fun h => nomatch h⟩, ⟨h0.1, fun h => nomatch h⟩⟩
        · exact ⟨⟨h0.1, fun h => nomatch h⟩, ⟨(harr 1 _ le_rfl (by omega)).1, fun h => nomatch h⟩,
            ⟨heqO.1, fun h => nomatch h⟩, ⟨h0.1, fun h => nomatch h⟩⟩
        · exact ⟨⟨h0.1, fun h => nomatch h⟩, ⟨(harr 1 _ le_rfl (by omega)).1, fun h => nomatch h⟩,
            ⟨heqO.1, fun h => nomatch h⟩, ⟨h0.1, fun h => nomatch h⟩⟩
  · simp only [Layout.tautClause, Clause.relabel, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hl
    rcases hl with ⟨_, rfl | rfl | rfl, rfl⟩ <;>
      exact ⟨by simp [packVar_zero], fun _ => by simp [packVar_zero]⟩

/-! ### Part F: Branching CNF compilation for `PackedSpec` -/

/-- Big-endian `r`-bit encoding of `u : ℕ`, matching `BitString.binaryValue`. -/
private def natToBitString (r u : ℕ) : BitString r :=
  fun i => u.testBit (r - 1 - i.val)

private theorem ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    List.ofFn (natToBitString r u) = BitString.binaryWord r u := by
  have hrev := BitString.binaryWord_reverse_eq_lowBits hu
  have hbw : BitString.binaryWord r u = (BitString.lowBits r u).reverse := by
    rw [← hrev, List.reverse_reverse]
  rw [hbw]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_ofFn, natToBitString, List.getElem_reverse, BitString.lowBits,
    List.getElem_map, List.getElem_range, List.length_map, List.length_range]

private theorem binaryValue_ofFn_natToBitString {r u : ℕ} (hu : u < 2 ^ r) :
    BitString.binaryValue (List.ofFn (natToBitString r u)) = u := by
  rw [ofFn_natToBitString hu, BitString.binaryValue_binaryWord]

private theorem testBit_partner (e w k : ℕ) :
    (partner e w).testBit k = (w.testBit k ^^ decide (k = e)) := by
  unfold partner
  split_ifs with hb
  · rw [Nat.testBit_sub_two_pow hb k]
    by_cases hke : k = e
    · subst hke; simp [hb]
    · simp [hke]
  · have hbf : w.testBit e = false := Bool.eq_false_iff.mpr hb
    have hset : (w + 2 ^ e).testBit e = true := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hbf]; rfl
    have hsub := Nat.testBit_sub_two_pow hset k
    rw [Nat.add_sub_cancel] at hsub
    by_cases hke : k = e
    · subst hke; simp [hset, hbf]
    · simp only [hke, decide_false, Bool.bne_false, ne_eq, not_false_eq_true, decide_true,
        Bool.and_true] at hsub ⊢
      exact hsub.symm

private theorem testBit_low_eq (e w k : ℕ) :
    (low e w).testBit k = (w.testBit k && decide (k ≠ e)) := by
  unfold low
  split_ifs with hb
  · exact Nat.testBit_sub_two_pow hb k
  · have hbf : w.testBit e = false := Bool.eq_false_iff.mpr hb
    by_cases hke : k = e
    · subst hke; simp [hbf]
    · simp [hke]

private theorem testBit_add_two_pow_mul {τ lowVal high : ℕ} (hlow : lowVal < 2 ^ τ) (k : ℕ) :
    (lowVal + 2 ^ τ * high).testBit k =
      if k < τ then lowVal.testBit k else high.testBit (k - τ) := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlow]

/-- Little-endian `τ`-bit natural number reconstructed from an assignment `σ`. -/
private def bitsToNat : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, σ => bitsToNat n σ + if σ n then 2 ^ n else 0

private theorem bitsToNat_lt (τ : ℕ) (σ : ℕ → Bool) : bitsToNat τ σ < 2 ^ τ := by
  induction τ with
  | zero => simp [bitsToNat]
  | succ n ih =>
    simp only [bitsToNat, pow_succ]
    split_ifs <;> omega

private theorem testBit_bitsToNat (τ : ℕ) (σ : ℕ → Bool) (k : ℕ) :
    (bitsToNat τ σ).testBit k = if k < τ then σ k else false := by
  induction τ with
  | zero => simp [bitsToNat]
  | succ n ih =>
    unfold bitsToNat
    by_cases hσ : σ n = true
    · rw [ite_eq_left hσ]
      have hlt := bitsToNat_lt n σ
      have heq : bitsToNat n σ + 2 ^ n = bitsToNat n σ + 2 ^ n * 1 := by ring
      rw [heq, testBit_add_two_pow_mul hlt, ih]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hke : k = n
        · subst hke; simp [hσ]
        · have h1 : ¬ k < n + 1 := by omega
          have h2 : 1 ≤ k - n := by omega
          have hbit : (1 : ℕ).testBit (k - n) = false :=
            Nat.testBit_lt_two_pow (by
              calc (1 : ℕ) < 2 ^ 1 := by decide
                _ ≤ 2 ^ (k - n) := Nat.pow_le_pow_right (by decide) h2)
          simp [hkn, h1, hbit]
    · rw [ite_eq_right hσ, Nat.add_zero, ih]
      by_cases hkn : k < n
      · simp [hkn, show k < n + 1 by omega]
      · by_cases hke : k = n
        · subst hke; simp [Bool.eq_false_iff.mpr hσ]
        · simp [hkn, show ¬ k < n + 1 by omega]

/-- Whether input/cut wire `w` is fixed to a constant under wire mode `(mode, param)`:
`0` = constant `constLow`, `1` = `t`, `2` = `t + 1` (lowest zero bit `param`),
`3` = `partner param t`, `4` = `low param t`. -/
private def wireIsConst (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (τ ≤ k) || (mode == 0) || ((mode == 2) && decide (k ≤ param)) ||
      ((mode == 4) && (k == param)))

/-- Constant bit for wire `w` when `wireIsConst` holds. -/
private def wireConstVal (τ r mode param high constLow w : ℕ) : Bool :=
  let k := r - 1 - w
  if τ ≤ k then high.testBit (k - τ)
  else if mode == 0 then constLow.testBit k
  else if mode == 2 then k == param
  else false

/-- Whether wire `w` flips the literal sign (`mode = 3` at bit `param`). -/
private def wireFlip (τ r mode param w : ℕ) : Bool :=
  decide (w < r) &&
    let k := r - 1 - w
    (decide (k < τ) && (mode == 3) && (k == param))

/-- Target variable index `< τ + 3 * cutLen` for a non-constant wire `w`. -/
private def wireVar (τ r copyIdx cutLen w : ℕ) : ℕ :=
  if w < r then r - 1 - w else τ + copyIdx * cutLen + (w - r)

/-- Partially evaluate a single clause under a wire substitution map. -/
private def substClauseBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ) (cl : Clause ℕ) : CNF ℕ :=
  if cl.any fun lit => isC lit.1 && (cVal lit.1 == lit.2) then []
  else [cl.flatMap fun lit =>
    if isC lit.1 then [] else [(varF lit.1, lit.2 ^^ flipF lit.1)]]

/-- Partially evaluate an entire CNF under a wire substitution map. -/
private def substCNFBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ.flatMap (substClauseBy isC cVal flipF varF)

private theorem eval_substCNFBy (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    (φ : CNF ℕ) (σ : ℕ → Bool) :
    (substCNFBy isC cVal flipF varF φ).eval σ =
      φ.eval fun w => if isC w then cVal w else σ (varF w) ^^ flipF w := by
  rw [Bool.eq_iff_iff, substCNFBy, CNF.eval_flatMap_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun cl _ => ?_
  unfold substClauseBy
  split_ifs with hany
  · simp only [CNF.eval_nil, true_iff]
    obtain ⟨lit, hlit, hsat⟩ := List.any_eq_true.mp hany
    rw [Bool.and_eq_true, beq_iff_eq] at hsat
    rw [Clause.eval_eq_true_iff]
    exact ⟨lit, hlit, by simp [hsat.1, hsat.2]⟩
  · simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff,
      List.mem_flatMap]
    have hno : ∀ lit ∈ cl, isC lit.1 = true → cVal lit.1 ≠ lit.2 := by
      intro lit hlit hc heq
      exact hany (List.any_eq_true.mpr ⟨lit, hlit, by simp [hc, heq]⟩)
    constructor
    · rintro ⟨lit', ⟨lit, hlit, hmem⟩, hev⟩
      split_ifs at hmem with hc
      · exact nomatch hmem
      · rw [List.mem_singleton] at hmem
        subst hmem
        refine ⟨lit, hlit, ?_⟩
        rw [ite_eq_right hc]
        cases hσ : σ (varF lit.1) <;> cases hf : flipF lit.1 <;> cases hs : lit.2 <;> simp_all
    · rintro ⟨lit, hlit, hev⟩
      by_cases hc : isC lit.1 = true
      · rw [ite_eq_left hc] at hev
        exact absurd hev (hno lit hlit hc)
      · refine ⟨(varF lit.1, lit.2 ^^ flipF lit.1), ⟨lit, hlit, by simp [hc]⟩, ?_⟩
        rw [ite_eq_right hc] at hev
        cases hσ : σ (varF lit.1) <;> cases hf : flipF lit.1 <;> cases hs : lit.2 <;> simp_all

private theorem substCNFBy_width_and_vars (isC cVal flipF : ℕ → Bool) (varF : ℕ → ℕ)
    {φ : CNF ℕ} {K B : ℕ} (hK : ∀ cl ∈ φ, cl.length ≤ K)
    (hB : ∀ cl ∈ φ, ∀ lit ∈ cl, isC lit.1 = false → varF lit.1 < B) :
    (∀ cl ∈ substCNFBy isC cVal flipF varF φ, cl.length ≤ K) ∧
    (∀ cl ∈ substCNFBy isC cVal flipF varF φ, ∀ lit ∈ cl, lit.1 < B) := by
  have hflat_le : ∀ (cl : Clause ℕ),
      (cl.flatMap fun lit => if isC lit.1 then [] else
        [(varF lit.1, lit.2 ^^ flipF lit.1)]).length ≤ cl.length := by
    intro cl
    induction cl with
    | nil => simp
    | cons lit rest ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega
  constructor
  · intro cl hcl
    obtain ⟨cl₀, hcl₀, hmem⟩ := List.mem_flatMap.mp hcl
    unfold substClauseBy at hmem
    split_ifs at hmem
    · exact nomatch hmem
    · rw [List.mem_singleton] at hmem
      subst hmem
      exact (hflat_le cl₀).trans (hK cl₀ hcl₀)
  · intro cl hcl lit hlit
    obtain ⟨cl₀, hcl₀, hmem⟩ := List.mem_flatMap.mp hcl
    unfold substClauseBy at hmem
    split_ifs at hmem
    · exact nomatch hmem
    · rw [List.mem_singleton] at hmem
      subst hmem
      obtain ⟨lit₀, hlit₀, hmem'⟩ := List.mem_flatMap.mp hlit
      split_ifs at hmem' with hc
      · exact nomatch hmem'
      · rw [List.mem_singleton] at hmem'
        subst hmem'
        exact hB cl₀ hcl₀ lit₀ hlit₀ (Bool.eq_false_iff.mpr hc)

/-- Substituted template CNF for one literal copy `copyIdx ∈ {0, 1, 2}`. -/
private def substLitCopy (τ r copyIdx cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (mode param high constLow : ℕ) (sign : Bool) : CNF ℕ :=
  substCNFBy (wireIsConst τ r mode param) (wireConstVal τ r mode param high constLow)
    (wireFlip τ r mode param) (wireVar τ r copyIdx cutLen) (if sign then cnfF else cnfT)

private theorem substLitCopy_width_and_vars {τ r copyIdx cutLen K : ℕ} {cnfF cnfT : CNF ℕ}
    (hcopy : copyIdx < 3)
    (hF : (∀ cl ∈ cnfF, cl.length ≤ K) ∧ (∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen))
    (hT : (∀ cl ∈ cnfT, cl.length ≤ K) ∧ (∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen))
    (mode param high constLow : ℕ) (sign : Bool) :
    let φ := substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign
    (∀ cl ∈ φ, cl.length ≤ K) ∧ (∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < τ + 3 * cutLen) := by
  have hsrc : (∀ cl ∈ (if sign then cnfF else cnfT), cl.length ≤ K) ∧
      (∀ cl ∈ (if sign then cnfF else cnfT), ∀ lit ∈ cl, lit.1 < r + cutLen) := by
    cases sign
    · exact hT
    · exact hF
  refine substCNFBy_width_and_vars _ _ _ _ hsrc.1 fun cl hcl lit hlit hnc => ?_
  have hlt := hsrc.2 cl hcl lit hlit
  unfold wireVar
  split_ifs with hwr
  · unfold wireIsConst at hnc
    simp only [hwr, decide_true, Bool.true_and, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at hnc
    omega
  · have : copyIdx * cutLen + (lit.1 - r) < 3 * cutLen := by
      have h1 : copyIdx * cutLen + cutLen ≤ 3 * cutLen := by
        rw [show 3 * cutLen = 2 * cutLen + cutLen by ring]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right cutLen (by omega)) cutLen
      omega
    omega

/-- Mode relation between `(mode, param, constLow)` and the low `τ`-bit value `lowVal` at `t`. -/
private def WireModeRel (τ t mode param constLow lowVal : ℕ) : Prop :=
  (mode = 0 ∧ lowVal = constLow ∧ constLow < 2 ^ τ) ∨
  (mode = 1 ∧ lowVal = t) ∨
  (mode = 2 ∧ lowVal = t + 1 ∧ param < τ ∧ (∀ j < param, t.testBit j = true) ∧
    t.testBit param = false) ∨
  (mode = 3 ∧ lowVal = partner param t ∧ param < τ) ∨
  (mode = 4 ∧ lowVal = low param t ∧ param < τ)

private theorem lowVal_lt_of_wireModeRel {τ t mode param constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal) : lowVal < 2 ^ τ := by
  rcases hm with ⟨_, rfl, hc⟩ | ⟨_, rfl⟩ | ⟨_, rfl, hp, _, hfp⟩ | ⟨_, rfl, hp⟩ | ⟨_, rfl, hp⟩
  · exact hc
  · exact ht
  · have hne : t ≠ 2 ^ τ - 1 := by
      intro heq
      rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
      exact Bool.false_ne_true hfp.symm
    have : 1 ≤ 2 ^ τ := Nat.one_le_two_pow
    omega
  · exact partner_lt hp ht
  · exact (low_le param t).trans_lt ht

private theorem wireSubst_eq {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal)
    (σ : ℕ → Bool) (hσ : ∀ k < τ, σ k = t.testBit k)
    (z : Fin cutLen → Bool) (hz : ∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i)
    {w : ℕ} (hw : w < r + cutLen) :
    (if wireIsConst τ r mode param w then wireConstVal τ r mode param high constLow w
      else σ (wireVar τ r copyIdx cutLen w) ^^ wireFlip τ r mode param w) =
    (if hwr : w < r then natToBitString r (lowVal + 2 ^ τ * high) ⟨w, hwr⟩
      else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) := by
  have hlow_lt := lowVal_lt_of_wireModeRel ht hm
  by_cases hwr : w < r
  · simp only [hwr, ↓reduceDIte, natToBitString, testBit_add_two_pow_mul hlow_lt]
    set k := r - 1 - w with hk_def
    have hk_eq : r - 1 - w = k := hk_def.symm
    by_cases hkτ : τ ≤ k
    · have hnot : ¬ k < τ := by omega
      simp only [wireIsConst, wireConstVal, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
        Bool.true_or, ↓reduceIte, hnot]
    · have hklt : k < τ := by omega
      rcases hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hp, hones, hfp⟩ |
        ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩
      · simp [wireIsConst, wireConstVal, hwr, hk_eq, hkτ, hklt]
      · simp [wireIsConst, wireFlip, wireVar, hwr, hk_eq, hkτ, hklt, hσ k hklt]
      · rw [Nat.testBit_add_one_of_lowest hfp hones k]
        by_cases hkp : k ≤ param
        · simp only [wireIsConst, wireConstVal, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
            decide_false, Bool.false_or, beq_self_eq_true, hkp, Bool.and_self, Bool.or_true,
            ↓reduceIte, hklt, beq_iff_eq]
          by_cases hke : k = param
          · subst hke; simp [hfp]
          · simp [hke, hones k (by omega)]
        · simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, hk_eq, hkτ,
            decide_false, hkp, Bool.and_false, Bool.or_false,
            show (2 == 0) = false by decide, show (2 == 4) = false by decide,
            show (2 == 3) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Bool.xor_false, hklt]
          exact hσ k hklt
      · rw [testBit_partner]
        simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, Bool.true_and, hk_eq, hkτ,
          decide_false, show (3 == 0) = false by decide,
          show (3 == 2) = false by decide, show (3 == 4) = false by decide, Bool.false_and,
          Bool.or_false, Bool.false_eq_true, ↓reduceIte, hklt, beq_self_eq_true]
        rw [hσ k hklt]
        by_cases hke : k = param
        · subst hke; simp
        · simp [hke, beq_eq_false_iff_ne.mpr hke]
      · rw [testBit_low_eq]
        by_cases hke : k = param
        · subst hke
          simp [wireIsConst, wireConstVal, hwr, hk_eq, hkτ, hklt]
        · simp only [wireIsConst, wireFlip, wireVar, hwr, decide_true, hk_eq, hkτ,
            decide_false, show (4 == 0) = false by decide,
            show (4 == 2) = false by decide, show (4 == 3) = false by decide, Bool.false_and,
            beq_self_eq_true, beq_eq_false_iff_ne.mpr hke, Bool.and_false, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hklt, hke, ne_eq, not_false_eq_true,
            decide_true, Bool.and_true]
          exact hσ k hklt
  · have hwc : w - r < cutLen := by omega
    simp only [wireIsConst, wireFlip, wireVar, hwr, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, hwc, Bool.xor_false]
    exact hz ⟨w - r, hwc⟩

private theorem eval_congr_of_vars_lt {φ : CNF ℕ} {B : ℕ}
    (hB : ∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < B) {f g : ℕ → Bool} (hfg : ∀ w < B, f w = g w) :
    φ.eval f = φ.eval g := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  refine forall₂_congr fun cl hcl => ?_
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  refine exists_congr fun lit => and_congr_right fun hlit => ?_
  rw [hfg lit.1 (hB cl hcl lit hlit)]

/-- Unit clauses forcing `t.testBit k = true` for `k < p` and `t.testBit p = false`. -/
private def carryUnits (p : ℕ) : CNF ℕ :=
  ((List.range p).map fun k => [(k, true)]) ++ [[(p, false)]]

private theorem carryUnits_width_vars {K τ p : ℕ} (hK : 1 ≤ K) (hp : p < τ) :
    (∀ cl ∈ carryUnits p, cl.length ≤ K) ∧ (∀ cl ∈ carryUnits p, ∀ lit ∈ cl, lit.1 < τ) := by
  constructor
  · intro cl hcl
    simp only [carryUnits, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
    rcases hcl with ⟨k, _, rfl⟩ | rfl <;> simp [hK]
  · intro cl hcl lit hlit
    simp only [carryUnits, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hcl
    rcases hcl with ⟨k, hk, rfl⟩ | rfl
    · rw [List.mem_singleton] at hlit; subst hlit; omega
    · rw [List.mem_singleton] at hlit; subst hlit; exact hp

private theorem eval_carryUnits_iff (p : ℕ) (σ : ℕ → Bool) :
    (carryUnits p).eval σ = true ↔ (∀ k < p, σ k = true) ∧ σ p = false := by
  simp [carryUnits, CNF.eval_append, CNF.eval_map_eq_true_iff]

private theorem exists_lowest_false_lt {τ t : ℕ} (ht : t < 2 ^ τ - 1) :
    ∃ p < τ, (∀ k < p, t.testBit k = true) ∧ t.testBit p = false := by
  classical
  have hex : ∃ p, t.testBit p = false ∧ p < τ := by
    by_contra hall
    push Not at hall
    have heq : t = 2 ^ τ - 1 := by
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hk : k < τ
      · rw [decide_eq_true hk]
        exact Bool.eq_true_of_not_eq_false fun hf => by have := hall k hf; omega
      · rw [decide_eq_false hk]
        exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (show t < 2 ^ τ by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).2, fun k hk => ?_, (Nat.find_spec hex).1⟩
  have hnot := Nat.find_min hex hk
  have hkτ : k < τ := hk.trans (Nat.find_spec hex).2
  exact Bool.eq_true_of_not_eq_false fun hf => hnot ⟨hf, hkτ⟩

/-- Unit clauses enforcing `a ≤ t < 2 ^ τ` by branching on the highest bit `d` where `t > a`
(or `d = τ` for `t = a`). -/
private def geUnits (τ a d : ℕ) : CNF ℕ :=
  if d = τ then (List.range τ).map fun k => [(k, a.testBit k)]
  else if a.testBit d then [[]]
  else [(d, true)] :: (List.range (τ - (d + 1))).map fun i => [(d + 1 + i, a.testBit (d + 1 + i))]

private theorem geUnits_width_vars {K τ a d : ℕ} (hK : 1 ≤ K) (hd : d < τ + 1) :
    (∀ cl ∈ geUnits τ a d, cl.length ≤ K) ∧ (∀ cl ∈ geUnits τ a d, ∀ lit ∈ cl, lit.1 < τ) := by
  unfold geUnits
  split_ifs with hdτ ha
  · refine ⟨fun cl hcl => ?_, fun cl hcl lit hlit => ?_⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hcl; simp [hK]
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hcl
      rw [List.mem_range] at hk; rw [List.mem_singleton] at hlit; subst hlit; exact hk
  · exact ⟨fun cl hcl => by rw [List.mem_singleton] at hcl; subst hcl; simp,
      fun cl hcl _ hlit => by rw [List.mem_singleton] at hcl; subst hcl; exact nomatch hlit⟩
  · refine ⟨fun cl hcl => ?_, fun cl hcl lit hlit => ?_⟩
    · rcases List.mem_cons.mp hcl with rfl | hcl
      · simp [hK]
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcl; simp [hK]
    · rcases List.mem_cons.mp hcl with rfl | hcl
      · rw [List.mem_singleton] at hlit; subst hlit; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hcl
        rw [List.mem_range] at hi; rw [List.mem_singleton] at hlit; subst hlit; omega

private theorem lt_of_high_bit_lt {τ a b d : ℕ} (ha : a < 2 ^ τ) (hb : b < 2 ^ τ)
    (_hd : d < τ) (had : a.testBit d = false) (hbd : b.testBit d = true)
    (hhi : ∀ k, d < k → k < τ → b.testBit k = a.testBit k) : a < b := by
  have hq : a / 2 ^ (d + 1) = b / 2 ^ (d + 1) := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j (d + 1)]
    by_cases hj : d + 1 + j < τ
    · exact (hhi (d + 1 + j) (by omega) hj).symm
    · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  have ha_mod : a / 2 ^ d % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at had; omega
  have hb_mod : b / 2 ^ d % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hbd; exact hbd
  have ha_div : a / 2 ^ d = 2 * (a / 2 ^ (d + 1)) := by
    have h1 := Nat.div_add_mod (a / 2 ^ d) 2
    rw [ha_mod, Nat.div_div_eq_div_mul, ← pow_succ] at h1; omega
  have hb_div : b / 2 ^ d = 2 * (b / 2 ^ (d + 1)) + 1 := by
    have h1 := Nat.div_add_mod (b / 2 ^ d) 2
    rw [hb_mod, Nat.div_div_eq_div_mul, ← pow_succ] at h1; omega
  have ha_lt := Nat.mod_lt a (Nat.two_pow_pos d)
  have ha_eq := Nat.div_add_mod a (2 ^ d)
  have hb_eq := Nat.div_add_mod b (2 ^ d)
  have hdiv_lt : a / 2 ^ d + 1 ≤ b / 2 ^ d := by omega
  have hmul : 2 ^ d * (a / 2 ^ d + 1) ≤ 2 ^ d * (b / 2 ^ d) := Nat.mul_le_mul_left _ hdiv_lt
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

private theorem eval_geUnits_sound {τ a d t : ℕ} (ha : a < 2 ^ τ) (ht : t < 2 ^ τ)
    (hd : d < τ + 1) {σ : ℕ → Bool} (hσ : ∀ k < τ, σ k = t.testBit k)
    (hev : (geUnits τ a d).eval σ = true) : a ≤ t := by
  unfold geUnits at hev
  split_ifs at hev with hdτ had
  · simp only [CNF.eval_map_eq_true_iff, List.mem_range, Clause.eval_cons, Clause.eval_nil,
      Bool.or_false, Literal.eval_eq_true_iff] at hev
    have heq : a = t := by
      refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < τ
      · rw [← hσ k hk, hev k hk]
      · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact heq.le
  · simp at hev
  · simp only [CNF.eval_cons, Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
      Literal.eval_eq_true_iff, CNF.eval_map_eq_true_iff, List.mem_range] at hev
    have hdlt : d < τ := by omega
    refine (lt_of_high_bit_lt ha ht hdlt (Bool.eq_false_iff.mpr had)
      (by rw [← hσ d hdlt]; exact hev.1) fun k hdk hkτ => ?_).le
    have hki := hev.2 (k - (d + 1)) (by omega)
    rw [show d + 1 + (k - (d + 1)) = k by omega, hσ k hkτ] at hki
    exact hki

private theorem exists_eval_geUnits_of_le {τ a t : ℕ} (ha : a < 2 ^ τ) (ht : t < 2 ^ τ)
    (hle : a ≤ t) {σ : ℕ → Bool} (hσ : ∀ k < τ, σ k = t.testBit k) :
    ∃ d < τ + 1, (geUnits τ a d).eval σ = true := by
  classical
  by_cases heq : a = t
  · refine ⟨τ, by omega, ?_⟩
    simp only [geUnits, ↓reduceIte, CNF.eval_map_eq_true_iff, List.mem_range, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff]
    intro k hk
    rw [hσ k hk, heq]
  · have hlt : a < t := lt_of_le_of_ne hle heq
    have hS_ne : ((Finset.range τ).filter fun k => a.testBit k ≠ t.testBit k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq
      refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < τ
      · by_contra hne
        have hmem : k ∈ (Finset.range τ).filter fun k => a.testBit k ≠ t.testBit k :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hne⟩
        rw [hempty] at hmem; exact Finset.notMem_empty k hmem
      · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    set S := (Finset.range τ).filter fun k => a.testBit k ≠ t.testBit k
    set d := S.max' hS_ne
    have hd_mem : d ∈ S := Finset.max'_mem S hS_ne
    have hd_lt : d < τ := Finset.mem_range.mp (Finset.mem_filter.mp hd_mem).1
    have hd_ne : a.testBit d ≠ t.testBit d := (Finset.mem_filter.mp hd_mem).2
    have hhi : ∀ k, d < k → k < τ → t.testBit k = a.testBit k := by
      intro k hdk hkτ
      by_contra hne
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkτ, fun h => hne h.symm⟩
      have hle_d : k ≤ d := Finset.le_max' S k hk_mem
      omega
    have had : a.testBit d = false := by
      cases ha_d : a.testBit d
      · rfl
      · have htd : t.testBit d = false := by
          cases ht_d : t.testBit d
          · rfl
          · exact absurd (ha_d.trans ht_d.symm) hd_ne
        have hta := lt_of_high_bit_lt ht ha hd_lt htd ha_d fun k hdk hkτ => (hhi k hdk hkτ).symm
        omega
    have htd : t.testBit d = true := by
      cases ht_d : t.testBit d
      · exact absurd (had.trans ht_d.symm) hd_ne
      · rfl
    refine ⟨d, by omega, ?_⟩
    simp only [geUnits, Nat.ne_of_lt hd_lt, ↓reduceIte, had, Bool.false_eq_true, CNF.eval_cons,
      Bool.and_eq_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_eq_true_iff,
      CNF.eval_map_eq_true_iff, List.mem_range]
    refine ⟨by rw [hσ d hd_lt, htd], fun i hi => ?_⟩
    rw [hσ (d + 1 + i) (by omega)]
    exact hhi (d + 1 + i) (by omega) (by omega)

/-- Field index in `0 .. Λ.RB - 1` for `Layout.pay0 j w b` when `Λ.τ ≤ b < Λ.P`. -/
private def pay0Field (Λ : Layout) (j b : ℕ) : ℕ :=
  if b < Λ.τ + Λ.W then Λ.offPos j + (b - Λ.τ)
  else if b < Λ.τ + Λ.W + 2 then Λ.offTape j + (b - (Λ.τ + Λ.W))
  else Λ.offTape j + 6 + (b - (Λ.τ + Λ.W + 2))

private theorem pay0Field_lt_RB (Λ : Layout) {j b : ℕ} (hj : j < Λ.k) (hb : b < Λ.P) :
    pay0Field Λ j b < Λ.RB := by
  have hP : Λ.P = Λ.τ + Λ.W + 4 := rfl
  have hW : 0 < Λ.W := by unfold Layout.W; omega
  have hC := Λ.C_le_RB
  have htape : Λ.offTape j + 8 ≤ Λ.C := by unfold Layout.offTape Layout.C; omega
  have hpos : Λ.offPos j + Λ.W ≤ Λ.RB := by
    have : Λ.W * j + Λ.W ≤ Λ.W * Λ.k := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    unfold Layout.offPos Layout.RB; rw [Nat.mul_comm Λ.k] at *; omega
  unfold pay0Field; split_ifs <;> omega

private theorem packVar_pay0_of_ge (Λ : Layout) (R : ℕ) {j w b : ℕ} (hj : j < Λ.k) (hw : w < Λ.N)
    (hb1 : Λ.τ ≤ b) (hb2 : b < Λ.P) :
    packVar Λ R (Λ.pay0 j w b) = w + Λ.N * (1 + 8 * pay0Field Λ j b) := by
  have hnot : ¬ b < Λ.τ := by omega
  have hlt := pay0Field_lt_RB Λ hj hb2
  unfold Layout.pay0 pay0Field at *
  simp only [hnot, ↓reduceIte]
  split_ifs at hlt ⊢ <;> exact packVar_vRec Λ R hw hlt

/-- Block clause index parameterized by numeric family index `famIdx < 7`. -/
private def blockClauseIdxAt (Λ : Layout) (R famIdx inst gIdx s : ℕ) : ℕ :=
  4 * Λ.count .switch + (((famIdx * Λ.MAXI + inst) * Λ.G R + gIdx) * 4 + s)

private theorem blockClauseIdx_lt_two_pow_addressBits (Λ : Layout) (R : ℕ) {fam : Family}
    (hsw : fam ≠ .switch) {inst gIdx s : ℕ} (hinst : inst < Λ.count fam) (hg : gIdx < Λ.G R)
    (hs : s < 4) :
    blockClauseIdx Λ R fam inst gIdx s < 2 ^ Λ.addressBits R := by
  have hfi : fam.index < 7 := by cases fam <;> first | decide | exact absurd rfl hsw
  have hM : inst < Λ.MAXI := lt_of_lt_of_le hinst (Λ.count_le_MAXI hsw)
  have h1 : fam.index * Λ.MAXI + inst < 7 * Λ.MAXI := mul_add_lt_mul' hfi hM
  have h2 : (fam.index * Λ.MAXI + inst) * Λ.G R + gIdx < 7 * Λ.MAXI * Λ.G R :=
    mul_add_lt_mul' h1 hg
  have h28 : 7 * Λ.MAXI * Λ.G R * 4 = 28 * Λ.MAXI * Λ.G R := by ring
  have h3 : blockClauseIdx Λ R fam inst gIdx s <
      4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R := by
    unfold blockClauseIdx; omega
  exact h3.trans_le (Nat.le_pow_clog one_lt_two _)

/-- Branch CNF for a fixed 3-literal clause `cl` (all input wires constant). -/
private def fixedClauseBranchCNF (τ r N cutLen : ℕ) (cnfF cnfT : CNF ℕ) (cl : Clause ℕ) : CNF ℕ :=
  let litCopy (c : ℕ) : CNF ℕ :=
    let l := cl.getD c (0, true)
    substLitCopy τ r c cutLen cnfF cnfT 0 0 (l.1 / N) (l.1 % N) l.2
  litCopy 0 ++ litCopy 1 ++ litCopy 2

/-- Branch CNF for a shift-equivariant template clause `cl₀` with unit clauses `units` and carry
position `p`. -/
private def shiftedClauseBranchCNF (τ r N cutLen : ℕ) (cnfF cnfT : CNF ℕ) (units : CNF ℕ)
    (p : ℕ) (cl₀ : Clause ℕ) : CNF ℕ :=
  let litCopy (c : ℕ) : CNF ℕ :=
    let l := cl₀.getD c (0, true)
    let low₀ := l.1 % N
    let high₀ := l.1 / N
    let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
    substLitCopy τ r c cutLen cnfF cnfT mode p high₀ low₀ l.2
  units ++ litCopy 0 ++ litCopy 1 ++ litCopy 2

/-- Unit clauses for a switch branch `(ℓ, b, bBit)`. -/
private def switchUnits (τ ℓ b : ℕ) (bBit : Bool) : CNF ℕ :=
  if ℓ = 0 ∧ b < τ then [[(b, bBit)]] else []

/-- Branch CNF for a sorting-network switch `(j, ℓ, b, s, bBit)`. -/
private def switchBranchCNF (Λ : Layout) (r cutLen : ℕ) (cnfF cnfT : CNF ℕ)
    (j ℓ b s : ℕ) (bBit : Bool) : CNF ℕ :=
  let τ := Λ.τ
  let e := Λ.expo ℓ
  let oHigh := 2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)
  let cHigh := 3 + 8 * (j * Λ.L + ℓ)
  let aMode := if ℓ = 0 ∧ b < τ then 0 else 3
  let aHigh :=
    if ℓ = 0 ∧ b < τ then (if bBit ^^ decide (b = e) then 0 else 8)
    else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
    else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
  let bMode := if ℓ = 0 ∧ b < τ then 0 else 1
  let bHigh :=
    if ℓ = 0 ∧ b < τ then (if bBit then 0 else 8)
    else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
    else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
  let mk (copyIdx mode param high : ℕ) (sign : Bool) : CNF ℕ :=
    substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high 0 sign
  let body : CNF ℕ :=
    if s = 0 then
      mk 0 4 e cHigh false ++ mk 1 aMode e aHigh false ++ mk 2 1 0 oHigh true
    else if s = 1 then
      mk 0 4 e cHigh false ++ mk 1 aMode e aHigh true ++ mk 2 1 0 oHigh false
    else if s = 2 then
      mk 0 4 e cHigh true ++ mk 1 bMode 0 bHigh false ++ mk 2 1 0 oHigh true
    else
      mk 0 4 e cHigh true ++ mk 1 bMode 0 bHigh true ++ mk 2 1 0 oHigh false
  switchUnits τ ℓ b bBit ++ body

/-- Fixed `(famIdx, inst)` pairs whose clauses do not shift with `t`. -/
private def fixedInstPairs (Λ : Layout) (n : ℕ) : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0)] ++
    ((List.range n).map fun t => (4, t)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N))

/-- Shifted `(famIdx, inst₀)` template pairs for `t < Λ.N - 1`. -/
private def shiftedInstPairs (Λ : Layout) : List (ℕ × ℕ) :=
  [(3, 0)] ++
    ((List.range Λ.k).map fun j => (5, j)) ++
    ((List.range Λ.k).map fun j => (6, j * Λ.N + 1))

/-- Compile all `poly(|x|)` branch CNFs for `spec` from precomputed witness-circuit cut templates
`cnfF` (`target = false`) and `cnfT` (`target = true`). -/
private def allBranchCNFsFromTemplates (spec : PackedSpec) (x : List Bool) (cnfF cnfT : CNF ℕ)
    (cutLen : ℕ) : List (CNF ℕ) :=
  let Λ := spec.layout x
  let R := spec.D.pairs.length
  let r := packedWidthR Λ R
  let fixedCNFs : List (CNF ℕ) :=
    (fixedInstPairs Λ x.length).flatMap fun fi =>
      (List.range (Λ.G R)).flatMap fun gIdx =>
        (List.range 4).map fun s =>
          fixedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
            (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s))
  let shiftedCNFs : List (CNF ℕ) :=
    (shiftedInstPairs Λ).flatMap fun fi =>
      (List.range (Λ.G R)).flatMap fun gIdx =>
        (List.range 4).flatMap fun s =>
          let cl₀ := packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)
          (List.range Λ.τ).map fun p =>
            shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (carryUnits p) p cl₀
  let inSymGeCNFs : List (CNF ℕ) :=
    (List.range (Λ.G R)).flatMap fun gIdx =>
      (List.range 4).flatMap fun s =>
        let cl₀ := packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R 4 0 gIdx s)
        (List.range (Λ.τ + 1)).map fun d =>
          shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (geUnits Λ.τ x.length d) 0 cl₀
  let switchCNFs : List (CNF ℕ) :=
    (List.range Λ.k).flatMap fun j =>
      (List.range Λ.L).flatMap fun ℓ =>
        (List.range Λ.P).flatMap fun b =>
          (List.range 4).flatMap fun s =>
            (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]).map fun bBit =>
              switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit
  fixedCNFs ++ shiftedCNFs ++ inSymGeCNFs ++ switchCNFs

private theorem numVars_le_of_forall_lit_lt {φ : CNF ℕ} {B : ℕ}
    (h : ∀ cl ∈ φ, ∀ lit ∈ cl, lit.1 < B) : φ.numVars ≤ B := by
  rw [← CNF.length_distinctVars, ← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
  have hsub : φ.distinctVars.toFinset ⊆ Finset.range B := by
    intro v hv
    rw [Finset.mem_range]
    have hv' : v ∈ φ.vars := (CNF.mem_distinctVars).mp (List.mem_toFinset.mp hv)
    obtain ⟨lit, hlit, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨cl, hcl, hlit'⟩ := List.mem_flatten.mp hlit
    exact h cl hcl lit hlit'
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range B)

/-- Combine `t`-bits and three independent cut assignments `z₀, z₁, z₂` into one assignment on
`0 .. τ + 3 * cutLen - 1`. -/
private def combineBranchAssign (τ cutLen t : ℕ) (z0 z1 z2 : Fin cutLen → Bool) (v : ℕ) : Bool :=
  if v < τ then t.testBit v
  else if h0 : v - τ < cutLen then z0 ⟨v - τ, h0⟩
  else if h1 : v - (τ + cutLen) < cutLen then z1 ⟨v - (τ + cutLen), h1⟩
  else if h2 : v - (τ + 2 * cutLen) < cutLen then z2 ⟨v - (τ + 2 * cutLen), h2⟩
  else false

private theorem combineBranchAssign_lt {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    {k : ℕ} (hk : k < τ) :
    combineBranchAssign τ cutLen t z0 z1 z2 k = t.testBit k := by
  simp [combineBranchAssign, hk]

private theorem combineBranchAssign_copy0 {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    (i : Fin cutLen) :
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 0 * cutLen + i.val) = z0 i := by
  have hnot : ¬ (τ + 0 * cutLen + i.val < τ) := by omega
  have h0 : τ + 0 * cutLen + i.val - τ < cutLen := by omega
  simp only [combineBranchAssign, hnot, ↓reduceIte, h0, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private theorem combineBranchAssign_copy1 {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    (i : Fin cutLen) :
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 1 * cutLen + i.val) = z1 i := by
  have hnot : ¬ (τ + 1 * cutLen + i.val < τ) := by omega
  have h0 : ¬ (τ + 1 * cutLen + i.val - τ < cutLen) := by omega
  have h1 : τ + 1 * cutLen + i.val - (τ + cutLen) < cutLen := by omega
  simp only [combineBranchAssign, hnot, ↓reduceIte, h0, h1, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private theorem combineBranchAssign_copy2 {τ cutLen t : ℕ} (z0 z1 z2 : Fin cutLen → Bool)
    (i : Fin cutLen) :
    combineBranchAssign τ cutLen t z0 z1 z2 (τ + 2 * cutLen + i.val) = z2 i := by
  have hnot : ¬ (τ + 2 * cutLen + i.val < τ) := by omega
  have h0 : ¬ (τ + 2 * cutLen + i.val - τ < cutLen) := by omega
  have h1 : ¬ (τ + 2 * cutLen + i.val - (τ + cutLen) < cutLen) := by omega
  have h2 : τ + 2 * cutLen + i.val - (τ + 2 * cutLen) < cutLen := by omega
  simp only [combineBranchAssign, hnot, ↓reduceIte, h0, h1, h2, ↓reduceDIte]
  congr 1; ext; dsimp only; omega

private theorem clause_eval_three_eq_false_iff (f : ℕ → Bool) {cl : Clause ℕ}
    (hlen : cl.length = 3) :
    cl.eval f = false ↔
      f (cl.getD 0 (0, true)).1 = !(cl.getD 0 (0, true)).2 ∧
      f (cl.getD 1 (0, true)).1 = !(cl.getD 1 (0, true)).2 ∧
      f (cl.getD 2 (0, true)).1 = !(cl.getD 2 (0, true)).2 := by
  rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
      List.getD_cons_zero, List.getD_cons_succ, Literal.eval]
    cases f l0.1 <;> cases f l1.1 <;> cases f l2.1 <;>
      cases l0.2 <;> cases l1.2 <;> cases l2.2 <;> decide
  · simp at hlen

private theorem eval_substLitCopy_iff {τ r copyIdx cutLen t mode param high constLow lowVal : ℕ}
    {cnfF cnfT : CNF ℕ} {evalW : BitString r → Bool}
    (hF_vars : ∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (hT_vars : ∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < r + cutLen)
    (heval : ∀ (y : BitString r) (target : Bool), evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cutLen then z ⟨w - r, hwc⟩ else false) = true)
    (ht : t < 2 ^ τ) (hm : WireModeRel τ t mode param constLow lowVal)
    (sign : Bool) :
    (∀ (σ : ℕ → Bool), (∀ k < τ, σ k = t.testBit k) →
      (substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign).eval σ = true →
      evalW (natToBitString r (lowVal + 2 ^ τ * high)) = !sign) ∧
    (evalW (natToBitString r (lowVal + 2 ^ τ * high)) = !sign →
      ∃ z : Fin cutLen → Bool, ∀ (σ : ℕ → Bool), (∀ k < τ, σ k = t.testBit k) →
        (∀ i : Fin cutLen, σ (τ + copyIdx * cutLen + i.val) = z i) →
        (substLitCopy τ r copyIdx cutLen cnfF cnfT mode param high constLow sign).eval σ =
          true) := by
  have hsrc_eq : (if sign then cnfF else cnfT) = (if !sign then cnfT else cnfF) := by
    cases sign <;> rfl
  have hsrc_vars : ∀ cl ∈ (if !sign then cnfT else cnfF), ∀ lit ∈ cl, lit.1 < r + cutLen := by
    cases sign
    · exact hT_vars
    · exact hF_vars
  constructor
  · intro σ hσ hsat
    rw [heval]
    refine ⟨fun i => σ (τ + copyIdx * cutLen + i.val), ?_⟩
    rw [substLitCopy, hsrc_eq, eval_substCNFBy] at hsat
    exact (eval_congr_of_vars_lt hsrc_vars fun w hw =>
      (wireSubst_eq ht hm σ hσ (fun i => σ (τ + copyIdx * cutLen + i.val))
        (fun _ => rfl) hw).symm).trans hsat
  · intro hW
    obtain ⟨z, hz⟩ := (heval _ _).mp hW
    refine ⟨z, fun σ hσ hσz => ?_⟩
    rw [substLitCopy, hsrc_eq, eval_substCNFBy]
    exact (eval_congr_of_vars_lt hsrc_vars fun w hw => wireSubst_eq ht hm σ hσ z hσz hw).trans hz

private theorem eval_tautClause_relabel (f : ℕ → Bool) (g : ℕ → ℕ) :
    (Layout.tautClause.relabel g).eval f = true := by
  simp only [Layout.tautClause, Clause.relabel, List.map_cons, List.map_nil, Prod.map,
    Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval]
  cases f (g 0) <;> rfl

/-- Exact soundness, completeness, clause-width, and variable-count specification of
`allBranchCNFsFromTemplates`, decoupled from `circuitCutCNF`. -/
private theorem allBranchCNFsFromTemplates_spec (spec : PackedSpec) (x : List Bool)
    {K_chk cutLen : ℕ} {cnfF cnfT : CNF ℕ}
    (hF : (∀ cl ∈ cnfF, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfF, ∀ lit ∈ cl, lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen))
    (hT : (∀ cl ∈ cnfT, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ cnfT, ∀ lit ∈ cl, lit.1 < packedWidthR (spec.layout x) spec.D.pairs.length + cutLen))
    (evalW : BitString (packedWidthR (spec.layout x) spec.D.pairs.length) → Bool)
    (heval : ∀ (y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length)) (target : Bool),
      evalW y = target ↔
      ∃ z : Fin cutLen → Bool, (if target then cnfT else cnfF).eval
        (fun w => if hw : w < packedWidthR (spec.layout x) spec.D.pairs.length then y ⟨w, hw⟩
          else if hwc : w - packedWidthR (spec.layout x) spec.D.pairs.length < cutLen then
            z ⟨w - packedWidthR (spec.layout x) spec.D.pairs.length, hwc⟩ else false) = true) :
    let Λ := spec.layout x
    let R := spec.D.pairs.length
    let r := packedWidthR Λ R
    let cnfs := allBranchCNFsFromTemplates spec x cnfF cnfT cutLen
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cutLen) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval (fun v => evalW (natToBitString r v)) = true ↔
      ∀ φ ∈ cnfs, ¬ φ.Satisfiable) := by
  intro Λ R r cnfs
  have hfits : spec.D.Fits Λ := spec.fits x.length
  have hN := Λ.two_le_N
  have hN0 := layout_N_pos Λ
  have hN_eq : Λ.N = 2 ^ Λ.τ := rfl
  have hx_lt_N : x.length < Λ.N := by
    have h1 : x.length < x.length + spec.κ + 1 := by omega
    exact h1.trans (Nat.lt_two_pow_self (n := x.length + spec.κ + 1))
  have hL0 := layout_L_pos Λ
  have hP0 := layout_P_pos Λ
  have hG0 : 0 < Λ.G R := by unfold Layout.G; omega
  have hτ_pos : 0 < Λ.τ := by unfold Layout.τ; omega
  -- Helper: width & vars for append of CNFs
  have hApp {a b : CNF ℕ}
      (ha : (∀ cl ∈ a, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ a, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen))
      (hb : (∀ cl ∈ b, cl.length ≤ K_chk + 1) ∧ (∀ cl ∈ b, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen)) :
      (∀ cl ∈ a ++ b, cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ a ++ b, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) := by
    refine ⟨fun cl hcl => ?_, fun cl hcl => ?_⟩
    · rcases List.mem_append.mp hcl with h | h
      · exact ha.1 cl h
      · exact hb.1 cl h
    · rcases List.mem_append.mp hcl with h | h
      · exact ha.2 cl h
      · exact hb.2 cl h
  have hLit {c : ℕ} (hc : c < 3) (mode param high constLow : ℕ) (sign : Bool) :
      (∀ cl ∈ substLitCopy Λ.τ r c cutLen cnfF cnfT mode param high constLow sign,
        cl.length ≤ K_chk + 1) ∧
      (∀ cl ∈ substLitCopy Λ.τ r c cutLen cnfF cnfT mode param high constLow sign,
        ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) :=
    substLitCopy_width_and_vars hc hF hT mode param high constLow sign
  -- Helper: `switch` gate at `(j, ℓ, t, b, s)` matches `switchBranchCNF`
  have hSwitch_iff (j ℓ b s : ℕ) (hj : j < Λ.k) (hℓ : ℓ < Λ.L) (hb : b < Λ.P) (hs : s < 4) :
      (∀ t < Λ.N, (packedClauseAt Λ spec.D (x[·]?)
          (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s)).eval
          (fun v => evalW (natToBitString r v)) = true) ↔
      ∀ bBit ∈ (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]),
        ¬ (switchBranchCNF Λ r cutLen cnfF cnfT j ℓ b s bBit).Satisfiable := by
    set e := Λ.expo ℓ
    have he : e < Λ.τ := Λ.expo_lt hℓ
    set oHigh := 2 + 8 * ((j * Λ.L + ℓ) * Λ.P + b)
    set cHigh := 3 + 8 * (j * Λ.L + ℓ)
    have hclause_eq (t : ℕ) (ht : t < Λ.N) :
        packedClauseAt Λ spec.D (x[·]?) (4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s) =
        let o := t + Λ.N * oHigh
        let c := low e t + Λ.N * cHigh
        let a := packVar Λ R (Λ.arrAt j ℓ (partner e t) b)
        let bV := packVar Λ R (Λ.arrAt j ℓ t b)
        if s = 0 then [(c, false), (a, false), (o, true)]
        else if s = 1 then [(c, false), (a, true), (o, false)]
        else if s = 2 then [(c, true), (bV, false), (o, true)]
        else [(c, true), (bV, true), (o, false)] := by
      set inst := ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b
      have hinst_lt : inst < Λ.count .switch := by
        change ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.k * Λ.L * Λ.N * Λ.P
        exact mul_add_lt_mul' (mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) ht) hb
      have hi_lt : 4 * inst + s < 4 * Λ.countAt Family.switch.index := by
        rw [Λ.countAt_index]; omega
      have hdiv4 : (4 * inst + s) / 4 = inst := by
        rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hs, add_zero]
      have hmod4 : (4 * inst + s) % 4 = s := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      have hmodP : inst % Λ.P = b := by
        dsimp only [inst]; rw [Nat.mul_comm _ Λ.P, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      have hdivP : inst / Λ.P = (j * Λ.L + ℓ) * Λ.N + t := by
        dsimp only [inst]
        rw [Nat.mul_comm _ Λ.P, Nat.mul_add_div hP0, Nat.div_eq_of_lt hb, add_zero]
      have hmodN : inst / Λ.P % Λ.N = t := by
        rw [hdivP, Nat.mul_comm _ Λ.N, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      have hdivN : inst / Λ.P / Λ.N = j * Λ.L + ℓ := by
        rw [hdivP, Nat.mul_comm _ Λ.N, Nat.mul_add_div hN0, Nat.div_eq_of_lt ht, add_zero]
      have hmodL : inst / Λ.P / Λ.N % Λ.L = ℓ := by
        rw [hdivN, Nat.mul_comm _ Λ.L, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ]
      have hdivL : inst / Λ.P / Λ.N / Λ.L = j := by
        rw [hdivN, Nat.mul_comm _ Λ.L, Nat.mul_add_div hL0, Nat.div_eq_of_lt hℓ, add_zero]
      have ho : packVar Λ R (Λ.arrAt j (ℓ + 1) t b) = t + Λ.N * oHigh := by
        simp only [Layout.arrAt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact packVar_vArr Λ R hj hℓ ht hb
      have hc : packVar Λ R (Λ.vFlag j ℓ (low e t)) = low e t + Λ.N * cHigh :=
        packVar_vFlag Λ R hj hℓ ((low_le e t).trans_lt ht)
      unfold packedClauseAt Layout.clauseAt
      rw [ite_eq_left hi_lt, hdiv4, hmod4, Λ.famGatesAt_index]
      simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
        List.getD_cons_zero, hmodP, hmodN, hmodL, hdivL]
      unfold Gate.clause
      simp only [show Gate.Op.mux ≠ .and by decide, show Gate.Op.mux ≠ .or by decide,
        show Gate.Op.mux ≠ .xor by decide, show Gate.Op.mux ≠ .xnor by decide,
        show Gate.Op.mux ≠ .not by decide, ↓reduceIte]
      split_ifs <;>
        simp only [Clause.relabel, List.map_cons, List.map_nil, Prod.map, id_eq, ho, hc, e, R]
    have ha_rel (t : ℕ) (ht : t < Λ.N) (bBit : Bool) (hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit) :
        let aMode := if ℓ = 0 ∧ b < Λ.τ then 0 else 3
        let aHigh :=
          if ℓ = 0 ∧ b < Λ.τ then (if bBit ^^ decide (b = e) then 0 else 8)
          else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
          else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
        ∃ lowVal, packVar Λ R (Λ.arrAt j ℓ (partner e t) b) = lowVal + 2 ^ Λ.τ * aHigh ∧
          WireModeRel Λ.τ t aMode e 0 lowVal := by
      have hp_lt : partner e t < Λ.N := partner_lt he ht
      by_cases h0b : ℓ = 0 ∧ b < Λ.τ
      · refine ⟨0, ?_, Or.inl ⟨by simp [h0b], rfl, hN0⟩⟩
        have htb := hbit h0b
        have hpb : (partner e t).testBit b = (bBit ^^ decide (b = e)) := by
          rw [testBit_partner, htb]
        simp only [h0b, ↓reduceIte, Layout.arrAt, Layout.pay0, hpb, zero_add]
        cases bBit ^^ decide (b = e)
        · simp [Layout.vFF, packVar_one, hN_eq]
        · simp [Layout.vTT, packVar_zero]
      · refine ⟨partner e t, ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [h0b], rfl, he⟩)))⟩
        by_cases hℓ0 : ℓ = 0
        · have hbge : Λ.τ ≤ b := by omega
          have hnb : ¬ b < Λ.τ := by omega
          simp only [↓reduceIte, hℓ0, hnb, and_false, Layout.arrAt]
          exact packVar_pay0_of_ge Λ R hj hp_lt hbge hb
        · simp only [↓reduceIte, hℓ0, Layout.arrAt]
          exact packVar_vArr Λ R hj (by omega) hp_lt hb
    have hb_rel (t : ℕ) (ht : t < Λ.N) (bBit : Bool) (hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit) :
        let bMode := if ℓ = 0 ∧ b < Λ.τ then 0 else 1
        let bHigh :=
          if ℓ = 0 ∧ b < Λ.τ then (if bBit then 0 else 8)
          else if ℓ = 0 then 1 + 8 * pay0Field Λ j b
          else 2 + 8 * ((j * Λ.L + (ℓ - 1)) * Λ.P + b)
        ∃ lowVal, packVar Λ R (Λ.arrAt j ℓ t b) = lowVal + 2 ^ Λ.τ * bHigh ∧
          WireModeRel Λ.τ t bMode 0 0 lowVal := by
      by_cases h0b : ℓ = 0 ∧ b < Λ.τ
      · refine ⟨0, ?_, Or.inl ⟨by simp [h0b], rfl, hN0⟩⟩
        have htb := hbit h0b
        simp only [h0b, ↓reduceIte, Layout.arrAt, Layout.pay0, htb, zero_add]
        cases bBit
        · simp [Layout.vFF, packVar_one, hN_eq]
        · simp [Layout.vTT, packVar_zero]
      · refine ⟨t, ?_, Or.inr (Or.inl ⟨by simp [h0b], rfl⟩)⟩
        by_cases hℓ0 : ℓ = 0
        · have hbge : Λ.τ ≤ b := by omega
          have hnb : ¬ b < Λ.τ := by omega
          simp only [↓reduceIte, hℓ0, hnb, and_false, Layout.arrAt]
          exact packVar_pay0_of_ge Λ R hj ht hbge hb
        · simp only [↓reduceIte, hℓ0, Layout.arrAt]
          exact packVar_vArr Λ R hj (by omega) ht hb
    constructor
    · intro hall bBit _ ⟨σ, hσ_sat⟩
      set t := bitsToNat Λ.τ σ
      have ht : t < Λ.N := bitsToNat_lt Λ.τ σ
      have hσ_t : ∀ k < Λ.τ, σ k = t.testBit k := fun k hk => by
        rw [testBit_bitsToNat, ite_eq_left hk]
      have hcl := hall t ht
      rw [hclause_eq t ht] at hcl
      simp only [switchBranchCNF, CNF.eval_append, Bool.and_eq_true] at hσ_sat
      have hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit := fun h0b => by
        have hu := hσ_sat.1
        simp only [switchUnits, h0b, and_self, ↓reduceIte, CNF.eval_cons, CNF.eval_nil,
          Bool.and_true, Clause.eval_cons, Clause.eval_nil, Bool.or_false,
          Literal.eval_eq_true_iff] at hu
        rw [← hσ_t b h0b.2]; exact hu
      obtain ⟨aLow, haEq, haRel⟩ := ha_rel t ht bBit hbit
      obtain ⟨bLow, hbEq, hbRel⟩ := hb_rel t ht bBit hbit
      have hoRel : WireModeRel Λ.τ t 1 0 0 t := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hcRel : WireModeRel Λ.τ t 4 e 0 (low e t) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, he⟩)))
      have hbody := hσ_sat.2
      interval_cases s <;> simp only [show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, CNF.eval_append, Bool.and_eq_true] at hcl hbody
      · have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel false).1 σ hσ_t hbody.1.1
        have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht haRel false).1 σ hσ_t hbody.1.2
        have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel true).1 σ hσ_t hbody.2
        rw [← haEq] at h1; rw [hN_eq] at hcl
        dsimp only [r, cHigh, oHigh, Λ, R] at hcl
        dsimp only [Λ, R] at h0 h1 h2
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          h0, h1, h2] at hcl
        cases hcl
      · have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel false).1 σ hσ_t hbody.1.1
        have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht haRel true).1 σ hσ_t hbody.1.2
        have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel false).1 σ hσ_t hbody.2
        rw [← haEq] at h1; rw [hN_eq] at hcl
        dsimp only [r, cHigh, oHigh, Λ, R] at hcl
        dsimp only [Λ, R] at h0 h1 h2
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          h0, h1, h2] at hcl
        cases hcl
      · have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel true).1 σ hσ_t hbody.1.1
        have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hbRel false).1 σ hσ_t hbody.1.2
        have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel true).1 σ hσ_t hbody.2
        rw [← hbEq] at h1; rw [hN_eq] at hcl
        dsimp only [r, cHigh, oHigh, Λ, R] at hcl
        dsimp only [Λ, R] at h0 h1 h2
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          h0, h1, h2] at hcl
        cases hcl
      · have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel true).1 σ hσ_t hbody.1.1
        have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hbRel true).1 σ hσ_t hbody.1.2
        have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel false).1 σ hσ_t hbody.2
        rw [← hbEq] at h1; rw [hN_eq] at hcl
        dsimp only [r, cHigh, oHigh, Λ, R] at hcl
        dsimp only [Λ, R] at h0 h1 h2
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval,
          h0, h1, h2] at hcl
        cases hcl
    · intro hunsat t ht
      by_contra hne
      have hfalse := Bool.eq_false_iff.mpr hne
      rw [hclause_eq t ht] at hfalse
      set bBit : Bool := if ℓ = 0 ∧ b < Λ.τ then t.testBit b else false
      have hbBit_mem : bBit ∈ (if ℓ = 0 ∧ b < Λ.τ then [false, true] else [false]) := by
        split_ifs with h0b
        · cases t.testBit b <;> simp [bBit, h0b]
        · simp [bBit, h0b]
      have hbit : ℓ = 0 ∧ b < Λ.τ → t.testBit b = bBit := fun h0b => by simp [bBit, h0b]
      obtain ⟨aLow, haEq, haRel⟩ := ha_rel t ht bBit hbit
      obtain ⟨bLow, hbEq, hbRel⟩ := hb_rel t ht bBit hbit
      have hoRel : WireModeRel Λ.τ t 1 0 0 t := Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hcRel : WireModeRel Λ.τ t 4 e 0 (low e t) :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, he⟩)))
      apply hunsat bBit hbBit_mem
      have hunits_ok (z0 z1 z2 : Fin cutLen → Bool) :
          (switchUnits Λ.τ ℓ b bBit).eval (combineBranchAssign Λ.τ cutLen t z0 z1 z2) = true := by
        unfold switchUnits; split_ifs with h0b
        · simp [combineBranchAssign_lt z0 z1 z2 h0b.2, hbit h0b]
        · rfl
      interval_cases s <;> simp only [show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at hfalse
      · have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff _ rfl).mp hfalse
        rw [haEq] at h1
        obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel false).2 h0
        obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht haRel false).2 h1
        obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel true).2 h2
        refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
        simp only [switchBranchCNF, ↓reduceIte, CNF.eval_append, Bool.and_eq_true]
        exact ⟨hunits_ok z0 z1 z2,
          ⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy0 z0 z1 z2),
           hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy1 z0 z1 z2)⟩,
          hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy2 z0 z1 z2)⟩
      · have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff _ rfl).mp hfalse
        rw [haEq] at h1
        obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel false).2 h0
        obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht haRel true).2 h1
        obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel false).2 h2
        refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
        simp only [switchBranchCNF, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, CNF.eval_append,
          Bool.and_eq_true]
        exact ⟨hunits_ok z0 z1 z2,
          ⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy0 z0 z1 z2),
           hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy1 z0 z1 z2)⟩,
          hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy2 z0 z1 z2)⟩
      · have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff _ rfl).mp hfalse
        rw [hbEq] at h1
        obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel true).2 h0
        obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hbRel false).2 h1
        obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel true).2 h2
        refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
        simp only [switchBranchCNF, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ↓reduceIte, CNF.eval_append, Bool.and_eq_true]
        exact ⟨hunits_ok z0 z1 z2,
          ⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy0 z0 z1 z2),
           hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy1 z0 z1 z2)⟩,
          hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy2 z0 z1 z2)⟩
      · have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff _ rfl).mp hfalse
        rw [hbEq] at h1
        obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hcRel true).2 h0
        obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hbRel true).2 h1
        obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hoRel false).2 h2
        refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
        simp only [switchBranchCNF, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, CNF.eval_append, Bool.and_eq_true]
        exact ⟨hunits_ok z0 z1 z2,
          ⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy0 z0 z1 z2),
           hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
              (combineBranchAssign_copy1 z0 z1 z2)⟩,
          hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy2 z0 z1 z2)⟩
  -- Helper: fixed 3-literal clause `cl` matches `fixedClauseBranchCNF`
  have hFixed_iff (cl : Clause ℕ) (hlen : cl.length = 3) :
      cl.eval (fun v => evalW (natToBitString r v)) = true ↔
      ¬ (fixedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT cl).Satisfiable := by
    have hsplit (c : ℕ) : (cl.getD c (0, true)).1 =
        (cl.getD c (0, true)).1 % Λ.N + 2 ^ Λ.τ * ((cl.getD c (0, true)).1 / Λ.N) := by
      have := Nat.div_add_mod (cl.getD c (0, true)).1 Λ.N
      rw [hN_eq] at this ⊢; omega
    constructor
    · intro hcl ⟨σ, hσ_sat⟩
      set t := bitsToNat Λ.τ σ
      have ht : t < Λ.N := bitsToNat_lt Λ.τ σ
      have hσ_t : ∀ k < Λ.τ, σ k = t.testBit k := fun k hk => by
        rw [testBit_bitsToNat, ite_eq_left hk]
      have hrel (c : ℕ) : WireModeRel Λ.τ t 0 0 ((cl.getD c (0, true)).1 % Λ.N)
          ((cl.getD c (0, true)).1 % Λ.N) :=
        Or.inl ⟨rfl, rfl, Nat.mod_lt _ hN0⟩
      simp only [fixedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true] at hσ_sat
      have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht (hrel 0) _).1 σ hσ_t hσ_sat.1.1
      have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht (hrel 1) _).1 σ hσ_t hσ_sat.1.2
      have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht (hrel 2) _).1 σ hσ_t hσ_sat.2
      rw [← hsplit 0] at h0; rw [← hsplit 1] at h1; rw [← hsplit 2] at h2
      have hf := (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v)) hlen).mpr
        ⟨h0, h1, h2⟩
      rw [hcl] at hf; exact Bool.false_ne_true hf.symm
    · intro hunsat
      by_contra hne
      have hfalse := Bool.eq_false_iff.mpr hne
      have ⟨h0, h1, h2⟩ :=
        (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v)) hlen).mp hfalse
      rw [hsplit 0] at h0; rw [hsplit 1] at h1; rw [hsplit 2] at h2
      have hrel (c : ℕ) : WireModeRel Λ.τ 0 0 0 ((cl.getD c (0, true)).1 % Λ.N)
          ((cl.getD c (0, true)).1 % Λ.N) :=
        Or.inl ⟨rfl, rfl, Nat.mod_lt _ hN0⟩
      obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval hN0 (hrel 0) _).2 h0
      obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval hN0 (hrel 1) _).2 h1
      obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval hN0 (hrel 2) _).2 h2
      apply hunsat
      refine ⟨combineBranchAssign Λ.τ cutLen 0 z0 z1 z2, ?_⟩
      simp only [fixedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true]
      exact ⟨⟨hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy0 z0 z1 z2),
          hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
            (combineBranchAssign_copy1 z0 z1 z2)⟩,
        hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy2 z0 z1 z2)⟩
  -- Helper: wire mode relation for a literal of a shifted template clause
  have hShiftLit_rel (cl₀ : Clause ℕ) (hlen : cl₀.length = 3)
      (hlow : ∀ l ∈ cl₀, l.1 % Λ.N ≤ 1)
      (t p : ℕ) (ht : t < Λ.N)
      (hcarry : (∃ l ∈ cl₀, (l.1 / Λ.N) % 8 ≠ 0 ∧ l.1 % Λ.N = 1) →
        p < Λ.τ ∧ (∀ j < p, t.testBit j = true) ∧ t.testBit p = false)
      (c : ℕ) (hc : c < 3) :
      let l := cl₀.getD c (0, true)
      let low₀ := l.1 % Λ.N
      let high₀ := l.1 / Λ.N
      let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
      ∃ lowVal, shiftPacked Λ.N t l.1 = lowVal + 2 ^ Λ.τ * high₀ ∧
        WireModeRel Λ.τ t mode p low₀ lowVal := by
    have hmem : cl₀.getD c (0, true) ∈ cl₀ := List.getD_mem (0, true) (by omega)
    have hle1 : (cl₀.getD c (0, true)).1 % Λ.N ≤ 1 := hlow _ hmem
    set v := (cl₀.getD c (0, true)).1 with hv_def
    have hv_eq : v % Λ.N + Λ.N * (v / Λ.N) = v := by
      have := Nat.div_add_mod v Λ.N; omega
    have hv_rw : (cl₀.getD c (0, true)).1 = v := hv_def.symm
    by_cases htag : (v / Λ.N) % 8 = 0
    · refine ⟨v % Λ.N, ?_, Or.inl ⟨by simp only [hv_rw, htag, ↓reduceIte], rfl, Nat.mod_lt _ hN0⟩⟩
      unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte]; rw [← hN_eq, hv_eq]
    · by_cases hl0 : v % Λ.N = 0
      · refine ⟨t, ?_, Or.inr (Or.inl ⟨by simp only [hv_rw, htag, hl0, ↓reduceIte], rfl⟩)⟩
        unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte, hl0, ← hN_eq]; omega
      · have hl1 : v % Λ.N = 1 := by omega
        obtain ⟨hp, hones, hfp⟩ := hcarry ⟨cl₀.getD c (0, true), hmem, htag, hl1⟩
        refine ⟨t + 1, ?_, Or.inr (Or.inr (Or.inl
          ⟨by simp only [hv_rw, htag, hl0, ↓reduceIte], rfl, hp, hones, hfp⟩))⟩
        unfold shiftPacked; simp only [hv_rw, htag, ↓reduceIte, hl1, ← hN_eq]
  -- Helper: shifted template clause over `t < Λ.N - 1` (`carryUnits p`)
  have hShifted_iff (cl₀ : Clause ℕ) (hlen : cl₀.length = 3)
      (hlow : ∀ l ∈ cl₀, l.1 % Λ.N ≤ 1) :
      (∀ t < Λ.N - 1, (cl₀.relabel (shiftPacked Λ.N t)).eval
          (fun v => evalW (natToBitString r v)) = true) ↔
      ∀ p < Λ.τ, ¬ (shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (carryUnits p) p cl₀).Satisfiable := by
    have hrel_len (t : ℕ) : (cl₀.relabel (shiftPacked Λ.N t)).length = 3 := by
      simp [Clause.relabel, hlen]
    have hrel_getD (t c : ℕ) (hc : c < 3) :
        (cl₀.relabel (shiftPacked Λ.N t)).getD c (0, true) =
          (shiftPacked Λ.N t (cl₀.getD c (0, true)).1, (cl₀.getD c (0, true)).2) := by
      rw [Clause.relabel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < cl₀.length)]
      rfl
    constructor
    · intro hall p hp ⟨σ, hσ_sat⟩
      set t := bitsToNat Λ.τ σ
      have ht : t < Λ.N := bitsToNat_lt Λ.τ σ
      have hσ_t : ∀ k < Λ.τ, σ k = t.testBit k := fun k hk => by
        rw [testBit_bitsToNat, ite_eq_left hk]
      simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true] at hσ_sat
      obtain ⟨hones_σ, hfp_σ⟩ := (eval_carryUnits_iff p σ).mp hσ_sat.1.1.1
      have hones : ∀ k < p, t.testBit k = true := fun k hk => by
        rw [← hσ_t k (hk.trans hp)]; exact hones_σ k hk
      have hfp : t.testBit p = false := by rw [← hσ_t p hp]; exact hfp_σ
      have ht_sub : t < Λ.N - 1 := by
        have hne : t ≠ 2 ^ Λ.τ - 1 := fun heq => by
          rw [heq, Nat.testBit_two_pow_sub_one, decide_eq_true hp] at hfp
          exact Bool.false_ne_true hfp.symm
        omega
      have hcarry : (∃ l ∈ cl₀, (l.1 / Λ.N) % 8 ≠ 0 ∧ l.1 % Λ.N = 1) →
          p < Λ.τ ∧ (∀ j < p, t.testBit j = true) ∧ t.testBit p = false :=
        fun _ => ⟨hp, hones, hfp⟩
      obtain ⟨lv0, heq0, hr0⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 0 (by decide)
      obtain ⟨lv1, heq1, hr1⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 1 (by decide)
      obtain ⟨lv2, heq2, hr2⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 2 (by decide)
      have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr0 _).1 σ hσ_t hσ_sat.1.1.2
      have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr1 _).1 σ hσ_t hσ_sat.1.2
      have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr2 _).1 σ hσ_t hσ_sat.2
      rw [← heq0] at h0; rw [← heq1] at h1; rw [← heq2] at h2
      have hf := (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v))
        (hrel_len t)).mpr (by
          rw [hrel_getD t 0 (by decide), hrel_getD t 1 (by decide), hrel_getD t 2 (by decide)]
          exact ⟨h0, h1, h2⟩)
      rw [hall t ht_sub] at hf; exact Bool.false_ne_true hf.symm
    · intro hunsat t ht_sub
      by_contra hne
      have hfalse := Bool.eq_false_iff.mpr hne
      have ht : t < Λ.N := by omega
      obtain ⟨p, hp, hones, hfp⟩ := exists_lowest_false_lt (τ := Λ.τ) ht_sub
      have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v))
        (hrel_len t)).mp hfalse
      rw [hrel_getD t 0 (by decide)] at h0
      rw [hrel_getD t 1 (by decide)] at h1
      rw [hrel_getD t 2 (by decide)] at h2
      have hcarry : (∃ l ∈ cl₀, (l.1 / Λ.N) % 8 ≠ 0 ∧ l.1 % Λ.N = 1) →
          p < Λ.τ ∧ (∀ j < p, t.testBit j = true) ∧ t.testBit p = false :=
        fun _ => ⟨hp, hones, hfp⟩
      obtain ⟨lv0, heq0, hr0⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 0 (by decide)
      obtain ⟨lv1, heq1, hr1⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 1 (by decide)
      obtain ⟨lv2, heq2, hr2⟩ := hShiftLit_rel cl₀ hlen hlow t p ht hcarry 2 (by decide)
      rw [heq0] at h0; rw [heq1] at h1; rw [heq2] at h2
      obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr0 _).2 h0
      obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr1 _).2 h1
      obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr2 _).2 h2
      apply hunsat p hp
      refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
      simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true]
      refine ⟨⟨⟨(eval_carryUnits_iff p _).mpr ⟨fun k hk => ?_, ?_⟩,
        hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy0 z0 z1 z2)⟩,
        hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy1 z0 z1 z2)⟩,
        hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy2 z0 z1 z2)⟩
      · rw [combineBranchAssign_lt z0 z1 z2 (hk.trans hp)]; exact hones k hk
      · rw [combineBranchAssign_lt z0 z1 z2 hp]; exact hfp
  -- Helper: blank `inSym` template clause over `x.length ≤ t < Λ.N` (`geUnits`)
  have hInSymGe_iff (cl₀ : Clause ℕ) (hlen : cl₀.length = 3)
      (hzero : ∀ l ∈ cl₀, l.1 % Λ.N = 0) :
      (∀ t, x.length ≤ t → t < Λ.N → (cl₀.relabel (shiftPacked Λ.N t)).eval
          (fun v => evalW (natToBitString r v)) = true) ↔
      ∀ d < Λ.τ + 1, ¬ (shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (geUnits Λ.τ x.length d) 0 cl₀).Satisfiable := by
    have hlow : ∀ l ∈ cl₀, l.1 % Λ.N ≤ 1 := fun l hl => by rw [hzero l hl]; omega
    have hcarry_vac (t : ℕ) : (∃ l ∈ cl₀, (l.1 / Λ.N) % 8 ≠ 0 ∧ l.1 % Λ.N = 1) →
        0 < Λ.τ ∧ (∀ j < 0, t.testBit j = true) ∧ t.testBit 0 = false := by
      rintro ⟨l, hl, _, h1⟩; rw [hzero l hl] at h1; omega
    have hrel_len (t : ℕ) : (cl₀.relabel (shiftPacked Λ.N t)).length = 3 := by
      simp [Clause.relabel, hlen]
    have hrel_getD (t c : ℕ) (hc : c < 3) :
        (cl₀.relabel (shiftPacked Λ.N t)).getD c (0, true) =
          (shiftPacked Λ.N t (cl₀.getD c (0, true)).1, (cl₀.getD c (0, true)).2) := by
      rw [Clause.relabel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : c < cl₀.length)]
      rfl
    constructor
    · intro hall d hd ⟨σ, hσ_sat⟩
      set t := bitsToNat Λ.τ σ
      have ht : t < Λ.N := bitsToNat_lt Λ.τ σ
      have hσ_t : ∀ k < Λ.τ, σ k = t.testBit k := fun k hk => by
        rw [testBit_bitsToNat, ite_eq_left hk]
      simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true] at hσ_sat
      have hle := eval_geUnits_sound hx_lt_N ht hd hσ_t hσ_sat.1.1.1
      obtain ⟨lv0, heq0, hr0⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 0 (by decide)
      obtain ⟨lv1, heq1, hr1⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 1 (by decide)
      obtain ⟨lv2, heq2, hr2⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 2 (by decide)
      have h0 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr0 _).1 σ hσ_t hσ_sat.1.1.2
      have h1 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr1 _).1 σ hσ_t hσ_sat.1.2
      have h2 := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr2 _).1 σ hσ_t hσ_sat.2
      rw [← heq0] at h0; rw [← heq1] at h1; rw [← heq2] at h2
      have hf := (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v))
        (hrel_len t)).mpr (by
          rw [hrel_getD t 0 (by decide), hrel_getD t 1 (by decide), hrel_getD t 2 (by decide)]
          exact ⟨h0, h1, h2⟩)
      rw [hall t hle ht] at hf; exact Bool.false_ne_true hf.symm
    · intro hunsat t hle ht
      by_contra hne
      have hfalse := Bool.eq_false_iff.mpr hne
      have ⟨h0, h1, h2⟩ := (clause_eval_three_eq_false_iff (fun v => evalW (natToBitString r v))
        (hrel_len t)).mp hfalse
      rw [hrel_getD t 0 (by decide)] at h0
      rw [hrel_getD t 1 (by decide)] at h1
      rw [hrel_getD t 2 (by decide)] at h2
      obtain ⟨lv0, heq0, hr0⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 0 (by decide)
      obtain ⟨lv1, heq1, hr1⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 1 (by decide)
      obtain ⟨lv2, heq2, hr2⟩ := hShiftLit_rel cl₀ hlen hlow t 0 ht (hcarry_vac t) 2 (by decide)
      rw [heq0] at h0; rw [heq1] at h1; rw [heq2] at h2
      obtain ⟨z0, hz0⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr0 _).2 h0
      obtain ⟨z1, hz1⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr1 _).2 h1
      obtain ⟨z2, hz2⟩ := (eval_substLitCopy_iff hF.2 hT.2 heval ht hr2 _).2 h2
      obtain ⟨d, hd, hge_sat⟩ := exists_eval_geUnits_of_le hx_lt_N ht hle
        (σ := combineBranchAssign Λ.τ cutLen t z0 z1 z2)
        (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
      apply hunsat d hd
      refine ⟨combineBranchAssign Λ.τ cutLen t z0 z1 z2, ?_⟩
      simp only [shiftedClauseBranchCNF, CNF.eval_append, Bool.and_eq_true]
      exact ⟨⟨⟨hge_sat,
        hz0 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy0 z0 z1 z2)⟩,
        hz1 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy1 z0 z1 z2)⟩,
        hz2 _ (fun _ hk => combineBranchAssign_lt z0 z1 z2 hk)
          (combineBranchAssign_copy2 z0 z1 z2)⟩
  -- Part 1: clause width ≤ K_chk + 1 and numVars ≤ Λ.τ + 3 * cutLen
  constructor
  · intro φ hφ
    simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hφ
    rcases hφ with (((⟨fi, _, gIdx, _, s, _, rfl⟩ | ⟨fi, _, gIdx, _, s, _, p, hp, rfl⟩) |
        ⟨gIdx, _, s, _, d, hd, rfl⟩) | ⟨j, _, ℓ, _, b, _, s, _, bBit, _, rfl⟩)
    · suffices hbd : (∀ cl ∈ fixedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)),
          cl.length ≤ K_chk + 1) ∧
        (∀ cl ∈ fixedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (packedClauseAt Λ spec.D (x[·]?) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)),
          ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) from
        ⟨hbd.1, numVars_le_of_forall_lit_lt hbd.2⟩
      exact hApp (hApp (hLit (by decide) _ _ _ _ _) (hLit (by decide) _ _ _ _ _))
        (hLit (by decide) _ _ _ _ _)
    · have hu := carryUnits_width_vars (K := K_chk + 1) (by omega) hp
      have hu' : (∀ cl ∈ carryUnits p, cl.length ≤ K_chk + 1) ∧
          (∀ cl ∈ carryUnits p, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) :=
        ⟨hu.1, fun cl hcl lit hlit => lt_of_lt_of_le (hu.2 cl hcl lit hlit) (Nat.le_add_right _ _)⟩
      suffices hbd : (∀ cl ∈ shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (carryUnits p) p
          (packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)),
          cl.length ≤ K_chk + 1) ∧
        (∀ cl ∈ shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT (carryUnits p) p
          (packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)),
          ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) from
        ⟨hbd.1, numVars_le_of_forall_lit_lt hbd.2⟩
      exact hApp (hApp (hApp hu' (hLit (by decide) _ _ _ _ _))
        (hLit (by decide) _ _ _ _ _)) (hLit (by decide) _ _ _ _ _)
    · have hu := geUnits_width_vars (K := K_chk + 1) (a := x.length) (by omega) hd
      have hu' : (∀ cl ∈ geUnits Λ.τ x.length d, cl.length ≤ K_chk + 1) ∧
          (∀ cl ∈ geUnits Λ.τ x.length d, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) :=
        ⟨hu.1, fun cl hcl lit hlit => lt_of_lt_of_le (hu.2 cl hcl lit hlit) (Nat.le_add_right _ _)⟩
      suffices hbd : (∀ cl ∈ shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (geUnits Λ.τ x.length d) 0
          (packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R 4 0 gIdx s)),
          cl.length ≤ K_chk + 1) ∧
        (∀ cl ∈ shiftedClauseBranchCNF Λ.τ r Λ.N cutLen cnfF cnfT
          (geUnits Λ.τ x.length d) 0
          (packedClauseAt Λ spec.D (fun _ => none) (blockClauseIdxAt Λ R 4 0 gIdx s)),
          ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) from
        ⟨hbd.1, numVars_le_of_forall_lit_lt hbd.2⟩
      exact hApp (hApp (hApp hu' (hLit (by decide) _ _ _ _ _))
        (hLit (by decide) _ _ _ _ _)) (hLit (by decide) _ _ _ _ _)
    · have hu : (∀ cl ∈ switchUnits Λ.τ ℓ b bBit, cl.length ≤ K_chk + 1) ∧
          (∀ cl ∈ switchUnits Λ.τ ℓ b bBit, ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) := by
        unfold switchUnits; split_ifs with h0b
        · refine ⟨fun cl hcl => by rw [List.mem_singleton] at hcl; subst hcl; simp,
            fun cl hcl lit hlit => by
              rw [List.mem_singleton] at hcl; subst hcl; rw [List.mem_singleton] at hlit
              subst hlit; omega⟩
        · exact ⟨(fun _ h => nomatch h), (fun _ h _ _ => nomatch h)⟩
      unfold switchBranchCNF
      have hbody : ∀ (m0 p0 h0 m1 p1 h1 m2 p2 h2 : ℕ) (s0 s1 s2 : Bool),
          (∀ cl ∈ substLitCopy Λ.τ r 0 cutLen cnfF cnfT m0 p0 h0 0 s0 ++
              substLitCopy Λ.τ r 1 cutLen cnfF cnfT m1 p1 h1 0 s1 ++
              substLitCopy Λ.τ r 2 cutLen cnfF cnfT m2 p2 h2 0 s2, cl.length ≤ K_chk + 1) ∧
          (∀ cl ∈ substLitCopy Λ.τ r 0 cutLen cnfF cnfT m0 p0 h0 0 s0 ++
              substLitCopy Λ.τ r 1 cutLen cnfF cnfT m1 p1 h1 0 s1 ++
              substLitCopy Λ.τ r 2 cutLen cnfF cnfT m2 p2 h2 0 s2,
            ∀ lit ∈ cl, lit.1 < Λ.τ + 3 * cutLen) := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
        hApp (hApp (hLit (by decide) _ _ _ _ _) (hLit (by decide) _ _ _ _ _))
          (hLit (by decide) _ _ _ _ _)
      split_ifs
      all_goals
        refine (fun h => ⟨h.1, numVars_le_of_forall_lit_lt h.2⟩)
          (hApp hu (hbody _ _ _ _ _ _ _ _ _ _ _ _))
  -- Part 2: packedFormula evaluates to `true` iff every branch CNF is UNSAT
  have hlen_packed (X : ℕ → Option Bool) (i : ℕ) : (packedClauseAt Λ spec.D X i).length = 3 := by
    simp [packedClauseAt, Clause.relabel, Layout.length_clauseAt]
  set fW : ℕ → Bool := fun v => evalW (natToBitString r v)
  have hform_iff : (packedFormula Λ spec.D (x[·]?)).eval fW = true ↔
      ∀ i < 2 ^ Λ.addressBits R, (packedClauseAt Λ spec.D (x[·]?) i).eval fW = true := by
    simp [packedFormula, CNF.eval_map_eq_true_iff, R]
  rw [hform_iff]
  constructor
  · intro hall φ hφ
    simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_range] at hφ
    rcases hφ with (((⟨fi, hfi, gIdx, hg, s, hs, rfl⟩ | ⟨fi, hfi, gIdx, hg, s, hs, p, hp, rfl⟩) |
        ⟨gIdx, hg, s, hs, d, hd, rfl⟩) | ⟨j, hj, ℓ, hℓ, b, hb, s, hs, bBit, hbBit, rfl⟩)
    · refine (hFixed_iff _ (hlen_packed _ _)).mp (hall _ ?_)
      simp only [fixedInstPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hfi
      rcases hfi with ((rfl | rfl | rfl) | ⟨t, ht, rfl⟩) | ⟨j, hj, rfl⟩
      · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .consts) (by decide)
          (by change 0 < 1; omega) hg hs
      · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .init) (by decide)
          (by change 0 < 1; omega) hg hs
      · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .final) (by decide)
          (by change 0 < 1; omega) hg hs
      · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .inSym) (by decide)
          (by change t < Λ.N; omega) hg hs
      · exact blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .sorted) (by decide)
          (by change j * Λ.N < Λ.k * Λ.N; exact Nat.mul_lt_mul_of_pos_right hj hN0) hg hs
    · simp only [shiftedInstPairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hfi
      rcases hfi with (rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
      · have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdx Λ R .step 0 gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
          (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inl ⟨rfl, rfl⟩) hl).1
        refine ((hShifted_iff _ (hlen_packed _ _) hlow).mp (fun t ht => ?_)) p hp
        rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
          (fam := .step) (by decide) (by change t < Λ.N - 1; exact ht)
          (by change 0 < Λ.N - 1; omega) hg hs (famGates_step_shift Λ spec.D (x[·]?) ht)]
        exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .step) (by decide)
          (by change t < Λ.N - 1; exact ht) hg hs)
      · have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdx Λ R .workMove j gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
          (packed_low_le_one_of_template Λ spec.D hfits hg hs
            (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))) hl).1
        refine ((hShifted_iff _ (hlen_packed _ _) hlow).mp (fun t ht => ?_)) p hp
        have hinst_t : t * Λ.k + j < Λ.count .workMove := by
          change t * Λ.k + j < (Λ.N - 1) * Λ.k; exact mul_add_lt_mul' ht hj
        have hinst_0 : j < Λ.count .workMove := by
          change j < (Λ.N - 1) * Λ.k
          exact hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
        rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
          (fam := .workMove) (by decide) hinst_t hinst_0 hg hs
          (famGates_workMove_shift Λ spec.D (x[·]?) ht hj)]
        exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .workMove) (by decide)
          hinst_t hg hs)
      · have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
            (blockClauseIdx Λ R .sorted (j * Λ.N + 1) gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
          (packed_low_le_one_of_template Λ spec.D hfits hg hs
            (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))) hl).1
        refine ((hShifted_iff _ (hlen_packed _ _) hlow).mp (fun t ht => ?_)) p hp
        have hinst_t : j * Λ.N + (t + 1) < Λ.count .sorted := by
          change j * Λ.N + (t + 1) < Λ.k * Λ.N; exact mul_add_lt_mul' hj (by omega)
        have hinst_1 : j * Λ.N + 1 < Λ.count .sorted := by
          change j * Λ.N + 1 < Λ.k * Λ.N; exact mul_add_lt_mul' hj (by omega)
        rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
          (fam := .sorted) (by decide) hinst_t hinst_1 hg hs
          (famGates_sorted_succ_shift Λ spec.D (x[·]?) ht hj)]
        exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .sorted) (by decide)
          hinst_t hg hs)
    · have hzero : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
          (blockClauseIdx Λ R .inSym 0 gIdx s), l.1 % Λ.N = 0 := fun l hl =>
        (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl
      refine ((hInSymGe_iff _ (hlen_packed _ _) hzero).mp (fun t hle ht => ?_)) d hd
      rw [← packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
        (fam := .inSym) (by decide) (by change t < Λ.N; exact ht) (by change 0 < Λ.N; exact hN0)
        hg hs (famGates_inSym_shift Λ spec.D (x[·]?) ht (List.getElem?_eq_none hle))]
      exact hall _ (blockClauseIdx_lt_two_pow_addressBits Λ R (fam := .inSym) (by decide)
        (by change t < Λ.N; exact ht) hg hs)
    · refine ((hSwitch_iff j ℓ b s hj hℓ hb hs).mp (fun t ht => hall _ ?_)) bBit hbBit
      have hinst : ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.count .switch := by
        change ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b < Λ.k * Λ.L * Λ.N * Λ.P
        exact mul_add_lt_mul' (mul_add_lt_mul' (mul_add_lt_mul' hj hℓ) ht) hb
      have hlt : 4 * (((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b) + s <
          4 * Λ.count .switch + 28 * Λ.MAXI * Λ.G R := by omega
      exact hlt.trans_le (Nat.le_pow_clog one_lt_two _)
  · intro hunsat i _
    have hSwitch_ok (inst s : ℕ) (hinst : inst < Λ.count .switch) (hs : s < 4) :
        (packedClauseAt Λ spec.D (x[·]?) (4 * inst + s)).eval fW = true := by
      have hsw_cnt : Λ.count .switch = Λ.k * Λ.L * Λ.N * Λ.P := rfl
      set b := inst % Λ.P
      set q1 := inst / Λ.P
      set t := q1 % Λ.N
      set q2 := q1 / Λ.N
      set ℓ := q2 % Λ.L
      set j := q2 / Λ.L
      have hb : b < Λ.P := Nat.mod_lt _ hP0
      have ht : t < Λ.N := Nat.mod_lt _ hN0
      have hℓ : ℓ < Λ.L := Nat.mod_lt _ hL0
      have hq1_lt : q1 < Λ.k * Λ.L * Λ.N := by
        rw [Nat.div_lt_iff_lt_mul hP0]; exact hsw_cnt ▸ hinst
      have hq2_lt : q2 < Λ.k * Λ.L := by
        rw [Nat.div_lt_iff_lt_mul hN0]; exact hq1_lt
      have hj : j < Λ.k := by
        rw [Nat.div_lt_iff_lt_mul hL0]; exact hq2_lt
      have hrec : inst = ((j * Λ.L + ℓ) * Λ.N + t) * Λ.P + b := by
        have e1 := Nat.div_add_mod inst Λ.P
        have e2 := Nat.div_add_mod q1 Λ.N
        have e3 := Nat.div_add_mod q2 Λ.L
        have hq2_eq : q2 = j * Λ.L + ℓ := by rw [Nat.mul_comm]; exact e3.symm
        have hq1_eq : q1 = q2 * Λ.N + t := by rw [Nat.mul_comm]; exact e2.symm
        have hi_eq : inst = q1 * Λ.P + b := by rw [Nat.mul_comm]; exact e1.symm
        rw [hi_eq, hq1_eq, hq2_eq]
      rw [hrec]
      refine ((hSwitch_iff j ℓ b s hj hℓ hb hs).mpr fun bBit hbBit => ?_) t ht
      refine hunsat _ ?_
      simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_range]
      exact Or.inr ⟨j, hj, ℓ, hℓ, b, hb, s, hs, bBit, hbBit, rfl⟩
    by_cases hsw : i < 4 * Λ.countAt Family.switch.index
    · have hinst : i / 4 < Λ.count .switch := by rw [Λ.countAt_index] at hsw; omega
      have hs : i % 4 < 4 := Nat.mod_lt i (by decide)
      rw [show i = 4 * (i / 4) + i % 4 by omega]
      exact hSwitch_ok (i / 4) (i % 4) hinst hs
    · set d := i - 4 * Λ.countAt Family.switch.index
      set s := d % 4
      set gIdx := d / 4 % Λ.G R
      set q := d / 4 / Λ.G R
      set famIdx := q / Λ.MAXI
      set inst := q % Λ.MAXI
      have hs : s < 4 := Nat.mod_lt d (by decide)
      have hg : gIdx < Λ.G R := Nat.mod_lt _ hG0
      by_cases hcond : inst < Λ.countAt famIdx ∧
          gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length
      · have hfam8 : famIdx < 8 := Λ.lt_eight_of_lt_countAt hcond.1
        obtain ⟨fam, hfam_idx⟩ := Family.exists_index_eq hfam8
        by_cases hfam_sw : fam = .switch
        · subst hfam_sw
          have hinst_sw : inst < Λ.count .switch := by
            rw [← hfam_idx, Λ.countAt_index] at hcond; exact hcond.1
          have hg0 : gIdx = 0 := by
            have hgl := hcond.2
            rw [← hfam_idx, Λ.famGatesAt_index] at hgl
            simp only [Layout.famGates, Layout.famDefs, Layout.famCons, List.nil_append,
              List.length_singleton] at hgl
            omega
          have heq_cl : packedClauseAt Λ spec.D (x[·]?) i =
              packedClauseAt Λ spec.D (x[·]?) (4 * inst + s) := by
            unfold packedClauseAt Layout.clauseAt
            rw [ite_eq_right hsw, ite_eq_left (by rw [Λ.countAt_index]; omega)]
            unfold Layout.blockClause
            change (if inst < Λ.countAt famIdx ∧
                gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length then
              ((Λ.famGatesAt spec.D (x[·]?) famIdx inst).getD gIdx default).clause s
              else Layout.tautClause).relabel (packVar Λ R) = _
            rw [ite_eq_left hcond, ← hfam_idx, hg0,
              show (4 * inst + s) / 4 = inst by omega, show (4 * inst + s) % 4 = s by omega]
          rw [heq_cl]
          exact hSwitch_ok inst s hinst_sw hs
        · have hi_eq : i = blockClauseIdx Λ R fam inst gIdx s := by
            have e1 : d = (d / 4) * 4 + s := by omega
            have e2 : d / 4 = q * Λ.G R + gIdx := by
              have := Nat.div_add_mod (d / 4) (Λ.G R); rw [Nat.mul_comm] at this; exact this.symm
            have e3 : q = famIdx * Λ.MAXI + inst := by
              have := Nat.div_add_mod q Λ.MAXI; rw [Nat.mul_comm] at this; exact this.symm
            unfold blockClauseIdx
            rw [← Λ.countAt_index .switch, hfam_idx]
            have : i = 4 * Λ.countAt Family.switch.index + d := by omega
            rw [this, e1, e2, e3]
          rw [hi_eq]
          have hinst_fam : inst < Λ.count fam := by
            rw [← hfam_idx, Λ.countAt_index] at hcond; exact hcond.1
          have hFixed_mem (fi : ℕ × ℕ) (hfi : fi ∈ fixedInstPairs Λ x.length) :
              (packedClauseAt Λ spec.D (x[·]?)
                (blockClauseIdxAt Λ R fi.1 fi.2 gIdx s)).eval fW = true := by
            refine (hFixed_iff _ (hlen_packed _ _)).mpr (hunsat _ ?_)
            simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inl ⟨fi, hfi, gIdx, hg, s, hs, rfl⟩))
          cases fam with
          | consts =>
            have h0 : inst = 0 := by change inst < 1 at hinst_fam; omega
            rw [h0]
            exact hFixed_mem (0, 0) (by simp [fixedInstPairs])
          | init =>
            have h0 : inst = 0 := by change inst < 1 at hinst_fam; omega
            rw [h0]
            exact hFixed_mem (1, 0) (by simp [fixedInstPairs])
          | final =>
            have h0 : inst = 0 := by change inst < 1 at hinst_fam; omega
            rw [h0]
            exact hFixed_mem (2, 0) (by simp [fixedInstPairs])
          | step =>
            have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
                (blockClauseIdx Λ R .step 0 gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
              (packed_low_le_one_of_template Λ spec.D hfits hg hs (Or.inl ⟨rfl, rfl⟩) hl).1
            rw [packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
              (fam := .step) (by decide) hinst_fam (by change 0 < Λ.N - 1; omega) hg hs
              (famGates_step_shift Λ spec.D (x[·]?) hinst_fam)]
            refine ((hShifted_iff _ (hlen_packed _ _) hlow).mpr fun p hp => hunsat _ ?_)
              inst hinst_fam
            simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inr ⟨(3, 0), by simp [shiftedInstPairs], gIdx, hg, s, hs,
              p, hp, rfl⟩))
          | inSym =>
            by_cases hlt_x : inst < x.length
            · exact hFixed_mem (4, inst) (by simp [fixedInstPairs, hlt_x])
            · have hle_x : x.length ≤ inst := Nat.le_of_not_lt hlt_x
              have hzero : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
                  (blockClauseIdx Λ R .inSym 0 gIdx s), l.1 % Λ.N = 0 := fun l hl =>
                (packed_low_le_one_of_template Λ spec.D hfits hg hs
                  (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl
              rw [packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
                (fam := .inSym) (by decide) hinst_fam (by change 0 < Λ.N; exact hN0) hg hs
                (famGates_inSym_shift Λ spec.D (x[·]?) hinst_fam (List.getElem?_eq_none hle_x))]
              refine ((hInSymGe_iff _ (hlen_packed _ _) hzero).mpr fun d hd => hunsat _ ?_)
                inst hle_x hinst_fam
              simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inr ⟨gIdx, hg, s, hs, d, hd, rfl⟩)
          | workMove =>
            have hk_pos : 0 < Λ.k := by
              change inst < (Λ.N - 1) * Λ.k at hinst_fam
              by_contra hk0; have : Λ.k = 0 := by omega
              rw [this, Nat.mul_zero] at hinst_fam; omega
            set j := inst % Λ.k
            set t := inst / Λ.k
            have hj : j < Λ.k := Nat.mod_lt _ hk_pos
            have ht : t < Λ.N - 1 := by
              rw [Nat.div_lt_iff_lt_mul hk_pos]; exact hinst_fam
            have hinst_eq : inst = t * Λ.k + j := by
              have := Nat.div_add_mod inst Λ.k; rw [Nat.mul_comm] at this; exact this.symm
            have hinst_t : t * Λ.k + j < Λ.count .workMove := by rw [← hinst_eq]; exact hinst_fam
            have hinst_0 : j < Λ.count .workMove := by
              change j < (Λ.N - 1) * Λ.k
              exact hj.trans_le (Nat.le_mul_of_pos_left _ (by omega))
            have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
                (blockClauseIdx Λ R .workMove j gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
              (packed_low_le_one_of_template Λ spec.D hfits hg hs
                (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))) hl).1
            rw [hinst_eq, packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
              (fam := .workMove) (by decide) hinst_t hinst_0 hg hs
              (famGates_workMove_shift Λ spec.D (x[·]?) ht hj)]
            refine ((hShifted_iff _ (hlen_packed _ _) hlow).mpr fun p hp => hunsat _ ?_) t ht
            simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inr ⟨(5, j),
              List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr
                ⟨j, List.mem_range.mpr hj, rfl⟩)))),
              gIdx, hg, s, hs, p, hp, rfl⟩))
          | sorted =>
            set j := inst / Λ.N
            set u := inst % Λ.N
            have hu : u < Λ.N := Nat.mod_lt _ hN0
            have hj : j < Λ.k := by
              rw [Nat.div_lt_iff_lt_mul hN0]; exact hinst_fam
            have hinst_eq : inst = j * Λ.N + u := by
              have := Nat.div_add_mod inst Λ.N; rw [Nat.mul_comm] at this; exact this.symm
            by_cases hu0 : u = 0
            · rw [hinst_eq, hu0, Nat.add_zero]
              exact hFixed_mem (6, j * Λ.N)
                (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))
            · set t := u - 1
              have ht : t < Λ.N - 1 := by omega
              have hinst_t : inst = j * Λ.N + (t + 1) := by omega
              have hinst_t_lt : j * Λ.N + (t + 1) < Λ.count .sorted := by
                rw [← hinst_t]; exact hinst_fam
              have hinst_1 : j * Λ.N + 1 < Λ.count .sorted := by
                change j * Λ.N + 1 < Λ.k * Λ.N; exact mul_add_lt_mul' hj (by omega)
              have hlow : ∀ l ∈ packedClauseAt Λ spec.D (fun _ => none)
                  (blockClauseIdx Λ R .sorted (j * Λ.N + 1) gIdx s), l.1 % Λ.N ≤ 1 := fun l hl =>
                (packed_low_le_one_of_template Λ spec.D hfits hg hs
                  (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩))) hl).1
              rw [hinst_t, packedClauseAt_eq_relabel_of_gateMapVars Λ spec.D (x[·]?) (fun _ => none)
                (fam := .sorted) (by decide) hinst_t_lt hinst_1 hg hs
                (famGates_sorted_succ_shift Λ spec.D (x[·]?) ht hj)]
              refine ((hShifted_iff _ (hlen_packed _ _) hlow).mpr fun p hp => hunsat _ ?_) t ht
              simp only [cnfs, allBranchCNFsFromTemplates, List.mem_append, List.mem_flatMap,
                List.mem_map, List.mem_range]
              exact Or.inl (Or.inl (Or.inr ⟨(6, j * Λ.N + 1),
                List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)),
                gIdx, hg, s, hs, p, hp, rfl⟩))
          | switch => exact absurd rfl hfam_sw
      · unfold packedClauseAt Layout.clauseAt
        rw [ite_eq_right hsw]
        unfold Layout.blockClause
        change ((if inst < Λ.countAt famIdx ∧
            gIdx < (Λ.famGatesAt spec.D (x[·]?) famIdx inst).length then
          ((Λ.famGatesAt spec.D (x[·]?) famIdx inst).getD gIdx default).clause s
          else Layout.tautClause).relabel (packVar Λ R)).eval fW = true
        rw [ite_eq_right hcond]
        exact eval_tautClause_relabel fW (packVar Λ R)

/-! ### Part F2: Polynomial-time compilation of `allBranchCNFsFromTemplates` -/

private theorem computableInPolyTime_testBit {γ : Type} {encIn : γ ↪ List Bool}
    {t b : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a => (t a).testBit (b a)) encIn encBool :=
  ComputableInPolyTime.bne
    (ComputableInPolyTime.binary_and' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.binary_shiftRight' ht hb))
    (ComputableInPolyTime.const 0)

private theorem computableInPolyTime_substLitCopy :
    ComputableInPolyTime
      (fun p : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (CNF ℕ × CNF ℕ)) × Bool =>
        substLitCopy p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2
          p.1.2.1 p.1.2.2 p.1.1.2.1.1 p.1.1.2.1.2 p.1.1.2.2.1 p.1.1.2.2.2 p.2)
      (encProd
        (encProd
          (encProd (encProd (encProd encNat encNat) (encProd encNat encNat))
            (encProd (encProd encNat encNat) (encProd encNat encNat)))
          (encProd encCNF encCNF))
        encBool)
      encCNF := by
  open ComputableInPolyTime in
  let Par := ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × (CNF ℕ × CNF ℕ)) × Bool
  let encPar :=
    encProd
      (encProd
        (encProd (encProd (encProd encNat encNat) (encProd encNat encNat))
          (encProd (encProd encNat encNat) (encProd encNat encNat)))
        (encProd encCNF encCNF))
      encBool
  have hp1 : ComputableInPolyTime (fun p : Par => p.1) encPar _ := fst _ _
  have hnums : ComputableInPolyTime (fun p : Par => p.1.1) encPar _ := (fst _ _).comp hp1
  have h11 := (fst _ _).comp hnums
  have h12 := (snd _ _).comp hnums
  have hτ : ComputableInPolyTime (fun p : Par => p.1.1.1.1.1) encPar encNat :=
    (fst _ _).comp ((fst _ _).comp h11)
  have hr : ComputableInPolyTime (fun p : Par => p.1.1.1.1.2) encPar encNat :=
    (snd _ _).comp ((fst _ _).comp h11)
  have hcopy : ComputableInPolyTime (fun p : Par => p.1.1.1.2.1) encPar encNat :=
    (fst _ _).comp ((snd _ _).comp h11)
  have hcut : ComputableInPolyTime (fun p : Par => p.1.1.1.2.2) encPar encNat :=
    (snd _ _).comp ((snd _ _).comp h11)
  have hmode : ComputableInPolyTime (fun p : Par => p.1.1.2.1.1) encPar encNat :=
    (fst _ _).comp ((fst _ _).comp h12)
  have hparam : ComputableInPolyTime (fun p : Par => p.1.1.2.1.2) encPar encNat :=
    (snd _ _).comp ((fst _ _).comp h12)
  have hhigh : ComputableInPolyTime (fun p : Par => p.1.1.2.2.1) encPar encNat :=
    (fst _ _).comp ((snd _ _).comp h12)
  have hclow : ComputableInPolyTime (fun p : Par => p.1.1.2.2.2) encPar encNat :=
    (snd _ _).comp ((snd _ _).comp h12)
  have hcnfF : ComputableInPolyTime (fun p : Par => p.1.2.1) encPar encCNF :=
    (fst _ _).comp ((snd _ _).comp hp1)
  have hcnfT : ComputableInPolyTime (fun p : Par => p.1.2.2) encPar encCNF :=
    (snd _ _).comp ((snd _ _).comp hp1)
  have hsign : ComputableInPolyTime (fun p : Par => p.2) encPar encBool := snd _ _
  have hsrc : ComputableInPolyTime (fun p : Par => if p.2 then p.1.2.1 else p.1.2.2)
      encPar encCNF :=
    hsign.ite hcnfF hcnfT
  let encLit := encProd encNat encBool
  let Q := Par × (ℕ × Bool)
  let encQ := encProd encPar encLit
  have hqP := fst encPar encLit
  have hqW : ComputableInPolyTime (fun q : Q => q.2.1) encQ encNat :=
    (fst encNat encBool).comp (snd encPar encLit)
  have hqS : ComputableInPolyTime (fun q : Q => q.2.2) encQ encBool :=
    (snd encNat encBool).comp (snd encPar encLit)
  have hτq := hτ.comp hqP
  have hrq := hr.comp hqP
  have hcopyq := hcopy.comp hqP
  have hcutq := hcut.comp hqP
  have hmodeq := hmode.comp hqP
  have hparamq := hparam.comp hqP
  have hhighq := hhigh.comp hqP
  have hclowq := hclow.comp hqP
  have hwr := binary_lt' hqW hrq
  have hk := binary_sub' (binary_sub' hrq (const 1)) hqW
  have hkge := binary_le' hτq hk
  have hklt := binary_lt' hk hτq
  have hisC : ComputableInPolyTime
      (fun q : Q => wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)
      encQ encBool :=
    (bool_and' hwr
      (bool_or'
        (bool_or'
          (bool_or' hkge (decide_eq' hmodeq (const 0)))
          (bool_and' (decide_eq' hmodeq (const 2)) (binary_le' hk hparamq)))
        (bool_and' (decide_eq' hmodeq (const 4)) (decide_eq' hk hparamq)))).of_enc_eq fun q =>
      congrArg encBool (by simp only [wireIsConst, Function.comp_apply]; rfl)
  have hcVal : ComputableInPolyTime
      (fun q : Q => wireConstVal q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
        q.1.1.1.2.2.1 q.1.1.1.2.2.2 q.2.1)
      encQ encBool :=
    (hkge.ite (computableInPolyTime_testBit hhighq (binary_sub' hk hτq))
      ((decide_eq' hmodeq (const 0)).ite (computableInPolyTime_testBit hclowq hk)
        ((decide_eq' hmodeq (const 2)).ite (decide_eq' hk hparamq) (const false)))).of_enc_eq
      fun q => congrArg encBool (by
        simp only [wireConstVal, Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
        rfl)
  have hflip : ComputableInPolyTime
      (fun q : Q => wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)
      encQ encBool :=
    (bool_and' hwr
      (bool_and' (bool_and' hklt (decide_eq' hmodeq (const 3)))
        (decide_eq' hk hparamq))).of_enc_eq fun q =>
      congrArg encBool (by simp only [wireFlip, Function.comp_apply]; rfl)
  have hvar : ComputableInPolyTime
      (fun q : Q => wireVar q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.2.1)
      encQ encNat :=
    (hwr.ite hk
      (binary_add' (binary_add' hτq (binary_mul' hcopyq hcutq)) (binary_sub' hqW hrq))).of_enc_eq
      fun q => congrArg encNat (by
        simp only [wireVar, Function.comp_apply, decide_eq_true_eq])
  have hbeqBool : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool :=
    of_finite _
  have hsatLit : ComputableInPolyTime
      (fun q : Q =>
        wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1 &&
        (wireConstVal q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
          q.1.1.1.2.2.1 q.1.1.1.2.2.2 q.2.1 == q.2.2))
      encQ encBool :=
    bool_and' hisC (hbeqBool.comp (hcVal.prod hqS))
  have hxor : ComputableInPolyTime
      (fun q : Q => q.2.2 ^^ wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2
        q.2.1)
      encQ encBool :=
    (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 ^^ p.2)).comp (hqS.prod hflip)
  have hlitMap : ComputableInPolyTime
      (fun q : Q =>
        if wireIsConst q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1 then []
        else [(wireVar q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2.1 q.1.1.1.1.2.2 q.2.1,
          q.2.2 ^^ wireFlip q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2.1.1 q.1.1.1.2.1.2 q.2.1)])
      encQ (encList encLit) :=
    hisC.ite (const []) ((hvar.prod hxor).cons' (const []))
  let C := Par × Clause ℕ
  let encC := encProd encPar (encClause encNat)
  have hcP := fst encPar (encClause encNat)
  have hcCl := snd encPar (encClause encNat)
  have hanySat := anyWith hsatLit hcP hcCl
  have hflatCl := flatMapWith hlitMap hcP hcCl
  have hclBody : ComputableInPolyTime
      (fun c : C => substClauseBy
        (wireIsConst c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2)
        (wireConstVal c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2
          c.1.1.1.2.2.1 c.1.1.1.2.2.2)
        (wireFlip c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.2.1.1 c.1.1.1.2.1.2)
        (wireVar c.1.1.1.1.1.1 c.1.1.1.1.1.2 c.1.1.1.1.2.1 c.1.1.1.1.2.2) c.2)
      encC encCNF :=
    (hanySat.ite (const []) (hflatCl.cons' (const []))).of_enc_eq fun _ => rfl
  exact (flatMapWithInput hsrc hclBody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_carryUnits :
    ComputableInPolyTime carryUnits encUnary encCNF := by
  open ComputableInPolyTime in
  have hleft : ComputableInPolyTime
      (fun p : ℕ => (List.range p).map fun k => [(k, true)]) encUnary encCNF :=
    mapWithInput range
      (((unary_to_binary.comp (snd encUnary encUnary)).prod (const true)).cons' (const []))
  have hright : ComputableInPolyTime (fun p : ℕ => [[(p, false)]]) encUnary encCNF :=
    (((unary_to_binary.prod (const false)).cons' (const [])).cons' (const []))
  exact (listAppend' hleft hright).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_geUnits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => geUnits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encUnary) encCNF := by
  open ComputableInPolyTime in
  let P := (ℕ × ℕ) × ℕ
  let encP := encProd (encProd encUnary encNat) encUnary
  have hτ : ComputableInPolyTime (fun p : P => p.1.1) encP encUnary :=
    (fst encUnary encNat).comp (fst (encProd encUnary encNat) encUnary)
  have ha : ComputableInPolyTime (fun p : P => p.1.2) encP encNat :=
    (snd encUnary encNat).comp (fst (encProd encUnary encNat) encUnary)
  have hd : ComputableInPolyTime (fun p : P => p.2) encP encUnary :=
    snd (encProd encUnary encNat) encUnary
  have hdBin := unary_to_binary.comp hd
  have hbranchEq : ComputableInPolyTime
      (fun p : P => (List.range p.1.1).map fun k => [(k, p.1.2.testBit k)]) encP encCNF :=
    mapWithInput (range.comp hτ)
      (((unary_to_binary.comp (snd encP encUnary)).prod
        (computableInPolyTime_testBit (ha.comp (fst encP encUnary))
          (unary_to_binary.comp (snd encP encUnary)))).cons' (const []))
  have hbitD := computableInPolyTime_testBit ha hdBin
  have htailLen := unary_sub' hτ (unary_add' hd (const 1))
  have hidx := binary_add' (binary_add' (hdBin.comp (fst encP encUnary)) (const 1))
    (unary_to_binary.comp (snd encP encUnary))
  have htail : ComputableInPolyTime
      (fun p : P => (List.range (p.1.1 - (p.2 + 1))).map fun i =>
        [(p.2 + 1 + i, p.1.2.testBit (p.2 + 1 + i))])
      encP encCNF :=
    mapWithInput (range.comp htailLen)
      ((hidx.prod (computableInPolyTime_testBit (ha.comp (fst encP encUnary)) hidx)).cons'
        (const []))
  have hhead : ComputableInPolyTime (fun p : P => [(p.2, true)]) encP (encClause encNat) :=
    (hdBin.prod (const true)).cons' (const [])
  have hbranchLt := hhead.cons' htail
  exact ((decide_eq' hd hτ).ite hbranchEq (hbitD.ite (const [[]]) hbranchLt)).of_enc_eq fun p =>
    congrArg encCNF (by simp only [geUnits, Function.comp_apply, decide_eq_true_eq])

private theorem computableInPolyTime_blockClauseIdxAt (spec : PackedSpec) :
    ComputableInPolyTime
      (fun b : List Bool × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        blockClauseIdxAt (spec.layout b.1) spec.D.pairs.length b.2.1.1 b.2.1.2 b.2.2.1 b.2.2.2)
      (encProd encBits (encProd (encProd encNat encNat) (encProd encUnary encUnary))) encNat := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  let encFI := encProd encNat encNat
  let encGS := encProd encUnary encUnary
  let encR := encProd encFI encGS
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' hκX (const 1)
  have hWX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).W) encBits encUnary :=
    unary_add' hτX (const 2)
  have hPX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).P) encBits encUnary :=
    unary_add' (unary_add' hτX hWX) (const 4)
  have hLX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).L) encBits encUnary :=
    ((length (encProd encUnary encUnary)).comp poly_packed_schedule).comp hτX
  have hGX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).G R) encBits encUnary :=
    (Layout.computableInPolyTime_G spec.k spec.S R).comp hκX
  have hNX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).N) encBits encNat :=
    binary_two_pow.comp hτX
  have hMAXIX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).MAXI) encBits encNat :=
    binary_mul' hNX (const (spec.k + 1))
  have hSwCntX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).count .switch)
      encBits encNat :=
    binary_mul' (binary_mul' (binary_mul' (const spec.k) (unary_to_binary.comp hLX)) hNX)
      (unary_to_binary.comp hPX)
  have bx := fst encBits encR
  have bfi := (fst encFI encGS).comp (snd encBits encR)
  have bgs := (snd encFI encGS).comp (snd encBits encR)
  have hfam := (fst encNat encNat).comp bfi
  have hinst := (snd encNat encNat).comp bfi
  have hg := unary_to_binary.comp ((fst encUnary encUnary).comp bgs)
  have hs := unary_to_binary.comp ((snd encUnary encUnary).comp bgs)
  exact binary_add' (binary_mul' (const 4) (hSwCntX.comp bx))
    (binary_add'
      (binary_mul'
        (binary_add'
          (binary_mul' (binary_add' (binary_mul' hfam (hMAXIX.comp bx)) hinst)
            (unary_to_binary.comp (hGX.comp bx)))
          hg)
        (const 4))
      hs)

private theorem computableInPolyTime_packedClauseAt_both (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (p.1[·]?) p.2)
      (encProd encBits encNat) (encClause encNat) ∧
    ComputableInPolyTime
      (fun p : List Bool × ℕ => packedClauseAt (spec.layout p.1) spec.D (fun _ => none) p.2)
      (encProd encBits encNat) (encClause encNat) := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hpackLit : ComputableInPolyTime
      (fun q : List Bool × (ℕ × Bool) => (packVar (spec.layout q.1) R q.2.1, q.2.2))
      (encProd encBits (encProd encNat encBool)) (encProd encNat encBool) :=
    ((computableInPolyTime_packVar spec).comp
      ((fst encBits (encProd encNat encBool)).prod
        ((fst encNat encBool).comp (snd encBits (encProd encNat encBool))))).prod
      ((snd encNat encBool).comp (snd encBits (encProd encNat encBool)))
  have hrelabel : ComputableInPolyTime
      (fun q : List Bool × Clause ℕ => q.2.relabel (packVar (spec.layout q.1) R))
      (encProd encBits (encClause encNat)) (encClause encNat) :=
    (mapWith hpackLit (fst encBits (encClause encNat))
      (snd encBits (encClause encNat))).of_enc_eq fun _ => rfl
  refine ⟨?_, ?_⟩
  · exact (hrelabel.comp ((fst encBits encNat).prod
      (Layout.computableInPolyTime_clauseAt spec.k spec.S spec.D hκX))).of_enc_eq fun _ => rfl
  · exact (hrelabel.comp ((fst encBits encNat).prod
      ((Layout.computableInPolyTime_clauseAt_symbol spec.k spec.S spec.D).comp
        (((hκX.comp (fst encBits encNat)).prod (snd encBits encNat)).prod
          (const (none : Option Bool)))))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_fixedClauseBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun q : ((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ =>
        fixedClauseBranchCNF (spec.layout q.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length) (spec.layout q.1.1.1).N q.1.2
          q.1.1.2.1 q.1.1.2.2 q.2)
      (encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encClause encNat))
      encCNF := by
  open ComputableInPolyTime in
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  let ACl := A × Clause ℕ
  let encACl := encProd encA (encClause encNat)
  have qa := fst encA (encClause encNat)
  have qcl := snd encA (encClause encNat)
  have qx : ComputableInPolyTime (fun q : ACl => q.1.1.1) encACl encBits :=
    ((fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp qa
  have qcnfs : ComputableInPolyTime (fun q : ACl => q.1.1.2) encACl (encProd encCNF encCNF) :=
    ((snd encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp qa
  have qcut : ComputableInPolyTime (fun q : ACl => q.1.2) encACl encNat :=
    unary_to_binary.comp ((snd (encProd encBits (encProd encCNF encCNF)) encUnary).comp qa)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' (unary_add' hlenX (const spec.κ)) (const 1)
  have qτ := unary_to_binary.comp (hτX.comp qx)
  have qr := unary_to_binary.comp ((computableInPolyTime_packedWidthR spec).comp qx)
  have qN := (binary_two_pow.comp hτX).comp qx
  have hcopy (c : ℕ) : ComputableInPolyTime
      (fun q : ACl =>
        let l := q.2.getD c (0, true)
        substLitCopy (spec.layout q.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1) spec.D.pairs.length)
          c q.1.2 q.1.1.2.1 q.1.1.2.2 0 0 (l.1 / (spec.layout q.1.1.1).N)
          (l.1 % (spec.layout q.1.1.1).N) l.2)
      encACl encCNF := by
    have hl := listGetDWithInput qcl (const c) (0, true)
    have hv := (fst encNat encBool).comp hl
    have hs := (snd encNat encBool).comp hl
    have hhi := binary_div' hv qN
    have hlo := binary_mod' hv qN
    exact (computableInPolyTime_substLitCopy.comp
      ((((((qτ.prod qr).prod ((const c).prod qcut)).prod
        (((const 0).prod (const 0)).prod (hhi.prod hlo))).prod qcnfs).prod hs))).of_enc_eq
      fun _ => rfl
  exact (listAppend' (listAppend' (hcopy 0) (hcopy 1)) (hcopy 2)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftedClauseBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun q : (((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × Clause ℕ) × (CNF ℕ × ℕ) =>
        shiftedClauseBranchCNF (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length) (spec.layout q.1.1.1.1).N
          q.1.1.2 q.1.1.1.2.1 q.1.1.1.2.2 q.2.1 q.2.2 q.1.2)
      (encProd
        (encProd (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encClause encNat))
        (encProd encCNF encNat))
      encCNF := by
  open ComputableInPolyTime in
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  let encACl := encProd encA (encClause encNat)
  let SBr := (A × Clause ℕ) × (CNF ℕ × ℕ)
  let encSBr := encProd encACl (encProd encCNF encNat)
  have qac := fst encACl (encProd encCNF encNat)
  have qup := snd encACl (encProd encCNF encNat)
  have qa := (fst encA (encClause encNat)).comp qac
  have qcl := (snd encA (encClause encNat)).comp qac
  have qu := (fst encCNF encNat).comp qup
  have qp := (snd encCNF encNat).comp qup
  have qx : ComputableInPolyTime (fun q : SBr => q.1.1.1.1) encSBr encBits :=
    ((fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp qa
  have qcnfs : ComputableInPolyTime (fun q : SBr => q.1.1.1.2) encSBr (encProd encCNF encCNF) :=
    ((snd encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp qa
  have qcut : ComputableInPolyTime (fun q : SBr => q.1.1.2) encSBr encNat :=
    unary_to_binary.comp ((snd (encProd encBits (encProd encCNF encCNF)) encUnary).comp qa)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' (unary_add' hlenX (const spec.κ)) (const 1)
  have qτ := unary_to_binary.comp (hτX.comp qx)
  have qr := unary_to_binary.comp ((computableInPolyTime_packedWidthR spec).comp qx)
  have qN := (binary_two_pow.comp hτX).comp qx
  have hcopy (c : ℕ) : ComputableInPolyTime
      (fun q : SBr =>
        let l := q.1.2.getD c (0, true)
        let low₀ := l.1 % (spec.layout q.1.1.1.1).N
        let high₀ := l.1 / (spec.layout q.1.1.1.1).N
        let mode := if high₀ % 8 = 0 then 0 else if low₀ = 0 then 1 else 2
        substLitCopy (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) spec.D.pairs.length) c q.1.1.2
          q.1.1.1.2.1 q.1.1.1.2.2 mode q.2.2 high₀ low₀ l.2)
      encSBr encCNF := by
    have hl := listGetDWithInput qcl (const c) (0, true)
    have hv := (fst encNat encBool).comp hl
    have hs := (snd encNat encBool).comp hl
    have hhi := binary_div' hv qN
    have hlo := binary_mod' hv qN
    have hmode : ComputableInPolyTime
        (fun q : SBr =>
          let l := q.1.2.getD c (0, true)
          if (l.1 / (spec.layout q.1.1.1.1).N) % 8 = 0 then 0
          else if l.1 % (spec.layout q.1.1.1.1).N = 0 then 1 else 2)
        encSBr encNat :=
      ((decide_eq' (binary_mod' hhi (const 8)) (const 0)).ite (const 0)
        ((decide_eq' hlo (const 0)).ite (const 1) (const 2))).of_enc_eq fun q =>
        congrArg encNat (by simp only [Layout.N, Function.comp_apply, decide_eq_true_eq]; rfl)
    exact (computableInPolyTime_substLitCopy.comp
      ((((((qτ.prod qr).prod ((const c).prod qcut)).prod
        ((hmode.prod qp).prod (hhi.prod hlo))).prod qcnfs).prod hs))).of_enc_eq
      fun _ => rfl
  exact (listAppend' (listAppend' (listAppend' qu (hcopy 0)) (hcopy 1)) (hcopy 2)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_switchBranchCNF (spec : PackedSpec) :
    ComputableInPolyTime
      (fun w : ((((((List Bool × (CNF ℕ × CNF ℕ)) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × Bool =>
        switchBranchCNF (spec.layout w.1.1.1.1.1.1.1)
          (packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length) w.1.1.1.1.1.2
          w.1.1.1.1.1.1.2.1 w.1.1.1.1.1.1.2.2 w.1.1.1.1.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2)
      (encProd (encProd (encProd (encProd (encProd
        (encProd (encProd encBits (encProd encCNF encCNF)) encUnary)
        encUnary) encUnary) encUnary) encUnary) encBool)
      encCNF := by
  open ComputableInPolyTime in
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  let encW1 := encProd encA encUnary
  let encW2 := encProd encW1 encUnary
  let encW3 := encProd encW2 encUnary
  let encW4 := encProd encW3 encUnary
  let W5 := (((((A × ℕ) × ℕ) × ℕ) × ℕ) × Bool)
  let encW5 := encProd encW4 encBool
  have ha5 := (fst encA encUnary).comp ((fst encW1 encUnary).comp
    ((fst encW2 encUnary).comp ((fst encW3 encUnary).comp (fst encW4 encBool))))
  have hj5 := (snd encA encUnary).comp ((fst encW1 encUnary).comp
    ((fst encW2 encUnary).comp ((fst encW3 encUnary).comp (fst encW4 encBool))))
  have hℓ5 := (snd encW1 encUnary).comp
    ((fst encW2 encUnary).comp ((fst encW3 encUnary).comp (fst encW4 encBool)))
  have hb5 := (snd encW2 encUnary).comp ((fst encW3 encUnary).comp (fst encW4 encBool))
  have hs5 := (snd encW3 encUnary).comp (fst encW4 encBool)
  have hbBit5 := snd encW4 encBool
  have hx5 : ComputableInPolyTime (fun w : W5 => w.1.1.1.1.1.1.1) encW5 encBits :=
    ((fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp ha5
  have hcnfs5 : ComputableInPolyTime (fun w : W5 => w.1.1.1.1.1.1.2) encW5
      (encProd encCNF encCNF) :=
    ((snd encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)).comp ha5
  have hcut5 := unary_to_binary.comp
    ((snd (encProd encBits (encProd encCNF encCNF)) encUnary).comp ha5)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' (unary_add' hlenX (const spec.κ)) (const 1)
  have hWX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).W) encBits encUnary :=
    unary_add' hτX (const 2)
  have hPX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).P) encBits encUnary :=
    unary_add' (unary_add' hτX hWX) (const 4)
  have hLX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).L) encBits encUnary :=
    ((length (encProd encUnary encUnary)).comp poly_packed_schedule).comp hτX
  have hτ5U := hτX.comp hx5
  have hτ5 := unary_to_binary.comp hτ5U
  have hr5 := unary_to_binary.comp ((computableInPolyTime_packedWidthR spec).comp hx5)
  have hW5 := unary_to_binary.comp (hWX.comp hx5)
  have hP5 := unary_to_binary.comp (hPX.comp hx5)
  have hL5 := unary_to_binary.comp (hLX.comp hx5)
  have hj5B := unary_to_binary.comp hj5
  have hℓ5B := unary_to_binary.comp hℓ5
  have hb5B := unary_to_binary.comp hb5
  have he5U : ComputableInPolyTime (fun w : W5 => (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2)
      encW5 encUnary :=
    ((snd encUnary encUnary).comp
      (listGetDWithInput (poly_packed_schedule.comp hτ5U) hℓ5 (0, 0))).of_enc_eq fun _ => rfl
  have he5 := unary_to_binary.comp he5U
  have hℓ0 := decide_eq' hℓ5B (const 0)
  have hbτ := binary_lt' hb5B hτ5
  have h0b := bool_and' hℓ0 hbτ
  have hC5 : ComputableInPolyTime (fun _ : W5 => spec.S + 8 + 8 * spec.k) encW5 encNat := const _
  have hoffPos := binary_add' hC5 (binary_mul' hW5 hj5B)
  have hoffTape := binary_add' (const (spec.S + 8)) (binary_mul' (const 8) hj5B)
  have hpay0 : ComputableInPolyTime
      (fun w : W5 => pay0Field (spec.layout w.1.1.1.1.1.1.1) w.1.1.1.1.2 w.1.1.2)
      encW5 encNat :=
    ((binary_lt' hb5B (binary_add' hτ5 hW5)).ite
      (binary_add' hoffPos (binary_sub' hb5B hτ5))
      ((binary_lt' hb5B (binary_add' (binary_add' hτ5 hW5) (const 2))).ite
        (binary_add' hoffTape (binary_sub' hb5B (binary_add' hτ5 hW5)))
        (binary_add' (binary_add' hoffTape (const 6))
          (binary_sub' hb5B (binary_add' (binary_add' hτ5 hW5) (const 2)))))).of_enc_eq
      fun w => congrArg encNat (by
        set Λ := spec.layout w.1.1.1.1.1.1.1
        have hC_eq : Λ.C = spec.S + 8 + 8 * spec.k := rfl
        have hpos_eq : Λ.offPos w.1.1.1.1.2 = spec.S + 8 + 8 * spec.k + Λ.W * w.1.1.1.1.2 := rfl
        have htape_eq : Λ.offTape w.1.1.1.1.2 = spec.S + 8 + 8 * w.1.1.1.1.2 := rfl
        dsimp only [pay0Field, Function.comp_apply]
        rw [hpos_eq, htape_eq]
        simp only [decide_eq_true_eq]
        rfl)
  have hoHigh := binary_add' (const 2) (binary_mul' (const 8)
    (binary_add' (binary_mul' (binary_add' (binary_mul' hj5B hL5) hℓ5B) hP5) hb5B))
  have hcHigh := binary_add' (const 3) (binary_mul' (const 8)
    (binary_add' (binary_mul' hj5B hL5) hℓ5B))
  have haMode := h0b.ite (const (encOut := encNat) 0) (const (encOut := encNat) 3)
  have hxorBE : ComputableInPolyTime
      (fun w : W5 => w.2 ^^ decide (w.1.1.2 = (spec.layout w.1.1.1.1.1.1.1).expo w.1.1.1.2))
      encW5 encBool :=
    (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
      (fun p : Bool × Bool => p.1 ^^ p.2)).comp (hbBit5.prod (decide_eq' hb5B he5))
  have hprev := binary_add' (const 2) (binary_mul' (const 8)
    (binary_add' (binary_mul' (binary_add' (binary_mul' hj5B hL5)
      (binary_sub' hℓ5B (const 1))) hP5) hb5B))
  have hpay0H := binary_add' (const 1) (binary_mul' (const 8) hpay0)
  have haHigh := h0b.ite (hxorBE.ite (const 0) (const 8)) (hℓ0.ite hpay0H hprev)
  have hbMode := h0b.ite (const (encOut := encNat) 0) (const (encOut := encNat) 1)
  have hbHigh := h0b.ite (hbBit5.ite (const 0) (const 8)) (hℓ0.ite hpay0H hprev)
  have hmk (c : ℕ) {mode param high : W5 → ℕ}
      (hm : ComputableInPolyTime mode encW5 encNat)
      (hp : ComputableInPolyTime param encW5 encNat)
      (hh : ComputableInPolyTime high encW5 encNat) (sign : Bool) :
      ComputableInPolyTime
        (fun w : W5 => substLitCopy (spec.layout w.1.1.1.1.1.1.1).τ
          (packedWidthR (spec.layout w.1.1.1.1.1.1.1) spec.D.pairs.length) c w.1.1.1.1.1.2
          w.1.1.1.1.1.1.2.1 w.1.1.1.1.1.1.2.2 (mode w) (param w) (high w) 0 sign)
        encW5 encCNF :=
    (computableInPolyTime_substLitCopy.comp
      ((((((hτ5.prod hr5).prod ((const c).prod hcut5)).prod
        ((hm.prod hp).prod (hh.prod (const 0)))).prod hcnfs5).prod (const sign)))).of_enc_eq
      fun _ => rfl
  have hswU : ComputableInPolyTime
      (fun w : W5 => switchUnits (spec.layout w.1.1.1.1.1.1.1).τ w.1.1.1.2 w.1.1.2 w.2)
      encW5 encCNF :=
    (h0b.ite (((hb5B.prod hbBit5).cons' (const [])).cons' (const [])) (const [])).of_enc_eq
      fun w => congrArg encCNF (by
        simp only [switchUnits, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq])
  have hb0 := listAppend' (listAppend' (hmk 0 (const 4) he5 hcHigh false)
    (hmk 1 haMode he5 haHigh false)) (hmk 2 (const 1) (const 0) hoHigh true)
  have hb1 := listAppend' (listAppend' (hmk 0 (const 4) he5 hcHigh false)
    (hmk 1 haMode he5 haHigh true)) (hmk 2 (const 1) (const 0) hoHigh false)
  have hb2 := listAppend' (listAppend' (hmk 0 (const 4) he5 hcHigh true)
    (hmk 1 hbMode (const 0) hbHigh false)) (hmk 2 (const 1) (const 0) hoHigh true)
  have hb3 := listAppend' (listAppend' (hmk 0 (const 4) he5 hcHigh true)
    (hmk 1 hbMode (const 0) hbHigh true)) (hmk 2 (const 1) (const 0) hoHigh false)
  have hbody := (decide_eq' hs5 (const 0)).ite hb0
    ((decide_eq' hs5 (const 1)).ite hb1 ((decide_eq' hs5 (const 2)).ite hb2 hb3))
  exact (listAppend' hswU hbody).of_enc_eq fun w => congrArg encCNF (by
    dsimp only [switchBranchCNF, Function.comp_apply]
    simp only [Bool.and_eq_true, decide_eq_true_eq])

section BranchListPolyTime

attribute [local irreducible] encUnary encNat encBool encCNF encProd encList
  packedClauseAt blockClauseIdxAt fixedClauseBranchCNF shiftedClauseBranchCNF switchBranchCNF
  packedWidthR carryUnits geUnits

private theorem computableInPolyTime_fixedBranchCNFs (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (fixedInstPairs (spec.layout a.1.1) a.1.1.length).flatMap fun fi =>
          (List.range ((spec.layout a.1.1).G spec.D.pairs.length)).flatMap fun gIdx =>
            (List.range 4).map fun s =>
              fixedClauseBranchCNF (spec.layout a.1.1).τ
                (packedWidthR (spec.layout a.1.1) spec.D.pairs.length)
                (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2
                (packedClauseAt (spec.layout a.1.1) spec.D (a.1.1[·]?)
                  (blockClauseIdxAt (spec.layout a.1.1) spec.D.pairs.length fi.1 fi.2 gIdx s)))
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hxA : ComputableInPolyTime (fun a : A => a.1.1) encA encBits :=
    (fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' hκX (const 1)
  have hGX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).G R) encBits encUnary :=
    (Layout.computableInPolyTime_G spec.k spec.S R).comp hκX
  have hNX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).N) encBits encNat :=
    binary_two_pow.comp hτX
  have hfixedPairs : ComputableInPolyTime
      (fun a : A => fixedInstPairs (spec.layout a.1.1) a.1.1.length)
      encA (encList (encProd encNat encNat)) := by
    have hmid : ComputableInPolyTime
        (fun a : A => (List.range a.1.1.length).map fun t => (4, t))
        encA (encList (encProd encNat encNat)) :=
      mapWithInput (range.comp (hlenX.comp hxA))
        ((const (encOut := encNat) 4).prod (unary_to_binary.comp (snd encA encUnary)))
    have hlast : ComputableInPolyTime
        (fun a : A => (List.range spec.k).map fun j => (6, j * (spec.layout a.1.1).N))
        encA (encList (encProd encNat encNat)) :=
      mapWithInput (const (List.range spec.k))
        ((const (encOut := encNat) 6).prod (binary_mul' (unary_to_binary.comp (snd encA encUnary))
          (hNX.comp (hxA.comp (fst encA encUnary)))))
    exact (listAppend' (listAppend' (const [(0, 0), (1, 0), (2, 0)]) hmid) hlast).of_enc_eq
      fun _ => rfl
  let F1 := A × (ℕ × ℕ)
  let encF1 := encProd encA (encProd encNat encNat)
  let F2 := F1 × ℕ
  let encF2 := encProd encF1 encUnary
  let F3 := F2 × ℕ
  let encF3 := encProd encF2 encUnary
  have ha3 : ComputableInPolyTime (fun q : F3 => q.1.1.1) encF3 encA :=
    (fst encA (encProd encNat encNat)).comp ((fst encF1 encUnary).comp (fst encF2 encUnary))
  have hfi3 : ComputableInPolyTime (fun q : F3 => q.1.1.2) encF3 (encProd encNat encNat) :=
    (snd encA (encProd encNat encNat)).comp ((fst encF1 encUnary).comp (fst encF2 encUnary))
  have hg3 : ComputableInPolyTime (fun q : F3 => q.1.2) encF3 encUnary :=
    (snd encF1 encUnary).comp (fst encF2 encUnary)
  have hs3 : ComputableInPolyTime (fun q : F3 => q.2) encF3 encUnary := snd encF2 encUnary
  have hidx3 : ComputableInPolyTime
      (fun q : F3 => blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encF3 encNat :=
    (computableInPolyTime_blockClauseIdxAt spec).comp
      ((hxA.comp ha3).prod (hfi3.prod (hg3.prod hs3)))
  have hcl3 : ComputableInPolyTime
      (fun q : F3 => packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (q.1.1.1.1.1[·]?)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2))
      encF3 (encClause encNat) :=
    (computableInPolyTime_packedClauseAt_both spec).1.comp ((hxA.comp ha3).prod hidx3)
  have hf3 : ComputableInPolyTime
      (fun q : F3 => fixedClauseBranchCNF (spec.layout q.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1).N q.1.1.1.2
        q.1.1.1.1.2.1 q.1.1.1.1.2.2
        (packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (q.1.1.1.1.1[·]?)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)))
      encF3 encCNF :=
    (computableInPolyTime_fixedClauseBranchCNF spec).comp (ha3.prod hcl3)
  have hf2 : ComputableInPolyTime
      (fun q : F2 => (List.range 4).map fun s =>
        fixedClauseBranchCNF (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) R) (spec.layout q.1.1.1.1).N q.1.1.2
          q.1.1.1.2.1 q.1.1.1.2.2
          (packedClauseAt (spec.layout q.1.1.1.1) spec.D (q.1.1.1.1[·]?)
            (blockClauseIdxAt (spec.layout q.1.1.1.1) R q.1.2.1 q.1.2.2 q.2 s)))
      encF2 (encList encCNF) :=
    mapWithInput (const (List.range 4)) hf3
  have hf1 : ComputableInPolyTime
      (fun q : F1 => (List.range ((spec.layout q.1.1.1).G R)).flatMap fun gIdx =>
        (List.range 4).map fun s =>
          fixedClauseBranchCNF (spec.layout q.1.1.1).τ
            (packedWidthR (spec.layout q.1.1.1) R) (spec.layout q.1.1.1).N q.1.2
            q.1.1.2.1 q.1.1.2.2
            (packedClauseAt (spec.layout q.1.1.1) spec.D (q.1.1.1[·]?)
              (blockClauseIdxAt (spec.layout q.1.1.1) R q.2.1 q.2.2 gIdx s)))
      encF1 (encList encCNF) :=
    flatMapWithInput (range.comp (hGX.comp (hxA.comp (fst encA (encProd encNat encNat))))) hf2
  exact flatMapWithInput hfixedPairs hf1

private theorem computableInPolyTime_shiftedBranchCNFs (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (shiftedInstPairs (spec.layout a.1.1)).flatMap fun fi =>
          (List.range ((spec.layout a.1.1).G spec.D.pairs.length)).flatMap fun gIdx =>
            (List.range 4).flatMap fun s =>
              let cl₀ := packedClauseAt (spec.layout a.1.1) spec.D (fun _ => none)
                (blockClauseIdxAt (spec.layout a.1.1) spec.D.pairs.length fi.1 fi.2 gIdx s)
              (List.range (spec.layout a.1.1).τ).map fun p =>
                shiftedClauseBranchCNF (spec.layout a.1.1).τ
                  (packedWidthR (spec.layout a.1.1) spec.D.pairs.length)
                  (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2 (carryUnits p) p cl₀)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hxA : ComputableInPolyTime (fun a : A => a.1.1) encA encBits :=
    (fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' hκX (const 1)
  have hGX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).G R) encBits encUnary :=
    (Layout.computableInPolyTime_G spec.k spec.S R).comp hκX
  have hNX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).N) encBits encNat :=
    binary_two_pow.comp hτX
  have hshiftedPairs : ComputableInPolyTime
      (fun a : A => shiftedInstPairs (spec.layout a.1.1))
      encA (encList (encProd encNat encNat)) := by
    have hlast : ComputableInPolyTime
        (fun a : A => (List.range spec.k).map fun j => (6, j * (spec.layout a.1.1).N + 1))
        encA (encList (encProd encNat encNat)) :=
      mapWithInput (const (List.range spec.k))
        ((const (encOut := encNat) 6).prod (binary_add'
          (binary_mul' (unary_to_binary.comp (snd encA encUnary))
            (hNX.comp (hxA.comp (fst encA encUnary))))
          (const 1)))
    exact (listAppend' (listAppend' (const [(3, 0)])
      (const ((List.range spec.k).map fun j => (5, j)))) hlast).of_enc_eq fun _ => rfl
  let S1 := A × (ℕ × ℕ)
  let encS1 := encProd encA (encProd encNat encNat)
  let S2 := S1 × ℕ
  let encS2 := encProd encS1 encUnary
  let S3 := S2 × ℕ
  let encS3 := encProd encS2 encUnary
  let S4 := S3 × ℕ
  let encS4 := encProd encS3 encUnary
  have ha3 : ComputableInPolyTime (fun q : S3 => q.1.1.1) encS3 encA :=
    (fst encA (encProd encNat encNat)).comp ((fst encS1 encUnary).comp (fst encS2 encUnary))
  have hfi3 : ComputableInPolyTime (fun q : S3 => q.1.1.2) encS3 (encProd encNat encNat) :=
    (snd encA (encProd encNat encNat)).comp ((fst encS1 encUnary).comp (fst encS2 encUnary))
  have hg3 : ComputableInPolyTime (fun q : S3 => q.1.2) encS3 encUnary :=
    (snd encS1 encUnary).comp (fst encS2 encUnary)
  have hs3 : ComputableInPolyTime (fun q : S3 => q.2) encS3 encUnary := snd encS2 encUnary
  have hidx3 : ComputableInPolyTime
      (fun q : S3 => blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      encS3 encNat :=
    (computableInPolyTime_blockClauseIdxAt spec).comp
      ((hxA.comp ha3).prod (hfi3.prod (hg3.prod hs3)))
  have hcl3 : ComputableInPolyTime
      (fun q : S3 => packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2))
      encS3 (encClause encNat) :=
    (computableInPolyTime_packedClauseAt_both spec).2.comp ((hxA.comp ha3).prod hidx3)
  have ha4 : ComputableInPolyTime (fun q : S4 => q.1.1.1.1) encS4 encA :=
    ha3.comp (fst encS3 encUnary)
  have hcl4 : ComputableInPolyTime
      (fun q : S4 => packedClauseAt (spec.layout q.1.1.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1.1) R q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.1.2))
      encS4 (encClause encNat) :=
    hcl3.comp (fst encS3 encUnary)
  have hp4 : ComputableInPolyTime (fun q : S4 => q.2) encS4 encUnary := snd encS3 encUnary
  have hf4 : ComputableInPolyTime
      (fun q : S4 => shiftedClauseBranchCNF (spec.layout q.1.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1.1).N q.1.1.1.1.2
        q.1.1.1.1.1.2.1 q.1.1.1.1.1.2.2 (carryUnits q.2) q.2
        (packedClauseAt (spec.layout q.1.1.1.1.1.1) spec.D (fun _ => none)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1.1) R q.1.1.1.2.1 q.1.1.1.2.2 q.1.1.2 q.1.2)))
      encS4 encCNF :=
    (computableInPolyTime_shiftedClauseBranchCNF spec).comp
      ((ha4.prod hcl4).prod ((computableInPolyTime_carryUnits.comp hp4).prod
        (unary_to_binary.comp hp4)))
  have hf3 : ComputableInPolyTime
      (fun q : S3 => (List.range (spec.layout q.1.1.1.1.1).τ).map fun p =>
        shiftedClauseBranchCNF (spec.layout q.1.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1).N q.1.1.1.2
          q.1.1.1.1.2.1 q.1.1.1.1.2.2 (carryUnits p) p
          (packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
            (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)))
      encS3 (encList encCNF) :=
    mapWithInput (range.comp (hτX.comp (hxA.comp ha3))) hf4
  have hf2 : ComputableInPolyTime
      (fun q : S2 => (List.range 4).flatMap fun s =>
        (List.range (spec.layout q.1.1.1.1).τ).map fun p =>
          shiftedClauseBranchCNF (spec.layout q.1.1.1.1).τ
            (packedWidthR (spec.layout q.1.1.1.1) R) (spec.layout q.1.1.1.1).N q.1.1.2
            q.1.1.1.2.1 q.1.1.1.2.2 (carryUnits p) p
            (packedClauseAt (spec.layout q.1.1.1.1) spec.D (fun _ => none)
              (blockClauseIdxAt (spec.layout q.1.1.1.1) R q.1.2.1 q.1.2.2 q.2 s)))
      encS2 (encList encCNF) :=
    flatMapWithInput (const (List.range 4)) hf3
  have hf1 : ComputableInPolyTime
      (fun q : S1 => (List.range ((spec.layout q.1.1.1).G R)).flatMap fun gIdx =>
        (List.range 4).flatMap fun s =>
          (List.range (spec.layout q.1.1.1).τ).map fun p =>
            shiftedClauseBranchCNF (spec.layout q.1.1.1).τ
              (packedWidthR (spec.layout q.1.1.1) R) (spec.layout q.1.1.1).N q.1.2
              q.1.1.2.1 q.1.1.2.2 (carryUnits p) p
              (packedClauseAt (spec.layout q.1.1.1) spec.D (fun _ => none)
                (blockClauseIdxAt (spec.layout q.1.1.1) R q.2.1 q.2.2 gIdx s)))
      encS1 (encList encCNF) :=
    flatMapWithInput (range.comp (hGX.comp (hxA.comp (fst encA (encProd encNat encNat))))) hf2
  exact flatMapWithInput hshiftedPairs hf1

private theorem computableInPolyTime_inSymGeBranchCNFs (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (List.range ((spec.layout a.1.1).G spec.D.pairs.length)).flatMap fun gIdx =>
          (List.range 4).flatMap fun s =>
            let cl₀ := packedClauseAt (spec.layout a.1.1) spec.D (fun _ => none)
              (blockClauseIdxAt (spec.layout a.1.1) spec.D.pairs.length 4 0 gIdx s)
            (List.range ((spec.layout a.1.1).τ + 1)).map fun d =>
              shiftedClauseBranchCNF (spec.layout a.1.1).τ
                (packedWidthR (spec.layout a.1.1) spec.D.pairs.length)
                (spec.layout a.1.1).N a.2 a.1.2.1 a.1.2.2
                (geUnits (spec.layout a.1.1).τ a.1.1.length d) 0 cl₀)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hxA : ComputableInPolyTime (fun a : A => a.1.1) encA encBits :=
    (fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' hκX (const 1)
  have hGX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).G R) encBits encUnary :=
    (Layout.computableInPolyTime_G spec.k spec.S R).comp hκX
  let I1 := A × ℕ
  let encI1 := encProd encA encUnary
  let I2 := I1 × ℕ
  let encI2 := encProd encI1 encUnary
  let I3 := I2 × ℕ
  let encI3 := encProd encI2 encUnary
  have ha2 : ComputableInPolyTime (fun q : I2 => q.1.1) encI2 encA :=
    (fst encA encUnary).comp (fst encI1 encUnary)
  have hg2 : ComputableInPolyTime (fun q : I2 => q.1.2) encI2 encUnary :=
    (snd encA encUnary).comp (fst encI1 encUnary)
  have hs2 : ComputableInPolyTime (fun q : I2 => q.2) encI2 encUnary := snd encI1 encUnary
  have hidx2 : ComputableInPolyTime
      (fun q : I2 => blockClauseIdxAt (spec.layout q.1.1.1.1) R 4 0 q.1.2 q.2)
      encI2 encNat :=
    (computableInPolyTime_blockClauseIdxAt spec).comp
      ((hxA.comp ha2).prod ((const (encOut := encProd encNat encNat) (4, 0)).prod (hg2.prod hs2)))
  have hcl2 : ComputableInPolyTime
      (fun q : I2 => packedClauseAt (spec.layout q.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1) R 4 0 q.1.2 q.2))
      encI2 (encClause encNat) :=
    (computableInPolyTime_packedClauseAt_both spec).2.comp ((hxA.comp ha2).prod hidx2)
  have ha3 : ComputableInPolyTime (fun q : I3 => q.1.1.1) encI3 encA :=
    ha2.comp (fst encI2 encUnary)
  have hcl3 : ComputableInPolyTime
      (fun q : I3 => packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
        (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R 4 0 q.1.1.2 q.1.2))
      encI3 (encClause encNat) :=
    hcl2.comp (fst encI2 encUnary)
  have hd3 : ComputableInPolyTime (fun q : I3 => q.2) encI3 encUnary := snd encI2 encUnary
  have hge3 : ComputableInPolyTime
      (fun q : I3 => geUnits (spec.layout q.1.1.1.1.1).τ q.1.1.1.1.1.length q.2) encI3 encCNF :=
    computableInPolyTime_geUnits.comp
      (((hτX.comp (hxA.comp ha3)).prod (unary_to_binary.comp (hlenX.comp (hxA.comp ha3)))).prod hd3)
  have hf3 : ComputableInPolyTime
      (fun q : I3 => shiftedClauseBranchCNF (spec.layout q.1.1.1.1.1).τ
        (packedWidthR (spec.layout q.1.1.1.1.1) R) (spec.layout q.1.1.1.1.1).N q.1.1.1.2
        q.1.1.1.1.2.1 q.1.1.1.1.2.2 (geUnits (spec.layout q.1.1.1.1.1).τ q.1.1.1.1.1.length q.2) 0
        (packedClauseAt (spec.layout q.1.1.1.1.1) spec.D (fun _ => none)
          (blockClauseIdxAt (spec.layout q.1.1.1.1.1) R 4 0 q.1.1.2 q.1.2)))
      encI3 encCNF :=
    (computableInPolyTime_shiftedClauseBranchCNF spec).comp
      ((ha3.prod hcl3).prod (hge3.prod (const (encOut := encNat) 0)))
  have hf2 : ComputableInPolyTime
      (fun q : I2 => (List.range ((spec.layout q.1.1.1.1).τ + 1)).map fun d =>
        shiftedClauseBranchCNF (spec.layout q.1.1.1.1).τ
          (packedWidthR (spec.layout q.1.1.1.1) R) (spec.layout q.1.1.1.1).N q.1.1.2
          q.1.1.1.2.1 q.1.1.1.2.2 (geUnits (spec.layout q.1.1.1.1).τ q.1.1.1.1.length d) 0
          (packedClauseAt (spec.layout q.1.1.1.1) spec.D (fun _ => none)
            (blockClauseIdxAt (spec.layout q.1.1.1.1) R 4 0 q.1.2 q.2)))
      encI2 (encList encCNF) :=
    mapWithInput (range.comp (unary_add' (hτX.comp (hxA.comp ha2)) (const 1))) hf3
  have hf1 : ComputableInPolyTime
      (fun q : I1 => (List.range 4).flatMap fun s =>
        (List.range ((spec.layout q.1.1.1).τ + 1)).map fun d =>
          shiftedClauseBranchCNF (spec.layout q.1.1.1).τ
            (packedWidthR (spec.layout q.1.1.1) R) (spec.layout q.1.1.1).N q.1.2
            q.1.1.2.1 q.1.1.2.2 (geUnits (spec.layout q.1.1.1).τ q.1.1.1.length d) 0
            (packedClauseAt (spec.layout q.1.1.1) spec.D (fun _ => none)
              (blockClauseIdxAt (spec.layout q.1.1.1) R 4 0 q.2 s)))
      encI1 (encList encCNF) :=
    flatMapWithInput (const (List.range 4)) hf2
  exact flatMapWithInput (range.comp (hGX.comp hxA)) hf1

private theorem computableInPolyTime_switchBranchCNFs (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        (List.range (spec.layout a.1.1).k).flatMap fun j =>
          (List.range (spec.layout a.1.1).L).flatMap fun ℓ =>
            (List.range (spec.layout a.1.1).P).flatMap fun b =>
              (List.range 4).flatMap fun s =>
                (if ℓ = 0 ∧ b < (spec.layout a.1.1).τ then [false, true] else [false]).map
                  fun bBit =>
                    switchBranchCNF (spec.layout a.1.1)
                      (packedWidthR (spec.layout a.1.1) spec.D.pairs.length) a.2
                      a.1.2.1 a.1.2.2 j ℓ b s bBit)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) := by
  open ComputableInPolyTime in
  let R := spec.D.pairs.length
  let A := (List Bool × (CNF ℕ × CNF ℕ)) × ℕ
  let encA := encProd (encProd encBits (encProd encCNF encCNF)) encUnary
  have hxA : ComputableInPolyTime (fun a : A => a.1.1) encA encBits :=
    (fst encBits (encProd encCNF encCNF)).comp
      (fst (encProd encBits (encProd encCNF encCNF)) encUnary)
  have hlenX : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hκX := unary_add' hlenX (const spec.κ)
  have hτX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).τ) encBits encUnary :=
    unary_add' hκX (const 1)
  have hWX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).W) encBits encUnary :=
    unary_add' hτX (const 2)
  have hPX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).P) encBits encUnary :=
    unary_add' (unary_add' hτX hWX) (const 4)
  have hLX : ComputableInPolyTime (fun x : List Bool => (spec.layout x).L) encBits encUnary :=
    ((length (encProd encUnary encUnary)).comp poly_packed_schedule).comp hτX
  let W1 := A × ℕ
  let encW1 := encProd encA encUnary
  let W2 := W1 × ℕ
  let encW2 := encProd encW1 encUnary
  let W3 := W2 × ℕ
  let encW3 := encProd encW2 encUnary
  let W4 := W3 × ℕ
  let encW4 := encProd encW3 encUnary
  have ha1 := fst encA encUnary
  have ha2 := ha1.comp (fst encW1 encUnary)
  have ha4 := ha2.comp ((fst encW2 encUnary).comp (fst encW3 encUnary))
  have hℓ4 := (snd encW1 encUnary).comp ((fst encW2 encUnary).comp (fst encW3 encUnary))
  have hb4 := (snd encW2 encUnary).comp (fst encW3 encUnary)
  have hbits4 : ComputableInPolyTime
      (fun w : W4 => if w.1.1.2 = 0 ∧ w.1.2 < (spec.layout w.1.1.1.1.1.1).τ
        then [false, true] else [false])
      encW4 (encList encBool) :=
    ((bool_and' (decide_eq' hℓ4 (const 0)) (unary_lt' hb4 (hτX.comp (hxA.comp ha4)))).ite
      (const [false, true]) (const [false])).of_enc_eq fun w => congrArg (encList encBool) (by
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq])
  have hf4 : ComputableInPolyTime
      (fun w : W4 => (if w.1.1.2 = 0 ∧ w.1.2 < (spec.layout w.1.1.1.1.1.1).τ
          then [false, true] else [false]).map fun bBit =>
        switchBranchCNF (spec.layout w.1.1.1.1.1.1)
          (packedWidthR (spec.layout w.1.1.1.1.1.1) R) w.1.1.1.1.2
          w.1.1.1.1.1.2.1 w.1.1.1.1.1.2.2 w.1.1.1.2 w.1.1.2 w.1.2 w.2 bBit)
      encW4 (encList encCNF) :=
    mapWithInput hbits4 (computableInPolyTime_switchBranchCNF spec)
  have hf3 : ComputableInPolyTime
      (fun w : W3 => (List.range 4).flatMap fun s =>
        (if w.1.2 = 0 ∧ w.2 < (spec.layout w.1.1.1.1.1).τ then [false, true] else [false]).map
          fun bBit =>
            switchBranchCNF (spec.layout w.1.1.1.1.1)
              (packedWidthR (spec.layout w.1.1.1.1.1) R) w.1.1.1.2
              w.1.1.1.1.2.1 w.1.1.1.1.2.2 w.1.1.2 w.1.2 w.2 s bBit)
      encW3 (encList encCNF) :=
    flatMapWithInput (const (List.range 4)) hf4
  have hf2 : ComputableInPolyTime
      (fun w : W2 => (List.range (spec.layout w.1.1.1.1).P).flatMap fun b =>
        (List.range 4).flatMap fun s =>
          (if w.2 = 0 ∧ b < (spec.layout w.1.1.1.1).τ then [false, true] else [false]).map
            fun bBit =>
              switchBranchCNF (spec.layout w.1.1.1.1)
                (packedWidthR (spec.layout w.1.1.1.1) R) w.1.1.2
                w.1.1.1.2.1 w.1.1.1.2.2 w.1.2 w.2 b s bBit)
      encW2 (encList encCNF) :=
    flatMapWithInput (range.comp (hPX.comp (hxA.comp ha2))) hf3
  have hf1 : ComputableInPolyTime
      (fun w : W1 => (List.range (spec.layout w.1.1.1).L).flatMap fun ℓ =>
        (List.range (spec.layout w.1.1.1).P).flatMap fun b =>
          (List.range 4).flatMap fun s =>
            (if ℓ = 0 ∧ b < (spec.layout w.1.1.1).τ then [false, true] else [false]).map
              fun bBit =>
                switchBranchCNF (spec.layout w.1.1.1)
                  (packedWidthR (spec.layout w.1.1.1) R) w.1.2
                  w.1.1.2.1 w.1.1.2.2 w.2 ℓ b s bBit)
      encW1 (encList encCNF) :=
    flatMapWithInput (range.comp (hLX.comp (hxA.comp ha1))) hf2
  exact flatMapWithInput (const (List.range spec.k)) hf1

private theorem computableInPolyTime_allBranchCNFsFromTemplates (spec : PackedSpec) :
    ComputableInPolyTime
      (fun a : (List Bool × (CNF ℕ × CNF ℕ)) × ℕ =>
        allBranchCNFsFromTemplates spec a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encProd (encProd encBits (encProd encCNF encCNF)) encUnary) (encList encCNF) :=
  ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend'
        (computableInPolyTime_fixedBranchCNFs spec)
        (computableInPolyTime_shiftedBranchCNFs spec))
      (computableInPolyTime_inSymGeBranchCNFs spec))
    (computableInPolyTime_switchBranchCNFs spec)

end BranchListPolyTime


/-- Compile all `poly(|x|)` branch CNFs for `(spec, x, code, cut)` using `circuitCutCNF`. -/
private def allBranchCNFsOfSpec (K_dep K_chk : ℕ) (spec : PackedSpec) (x : List Bool)
    (code : FullCode) (cut : List ℕ) : List (CNF ℕ) :=
  let r := packedWidthR (spec.layout x) spec.D.pairs.length
  let cnfF := circuitCutCNF K_dep K_chk r code cut false
  let cnfT := circuitCutCNF K_dep K_chk r code cut true
  allBranchCNFsFromTemplates spec x cnfF cnfT cut.length

private theorem allBranchCNFsOfSpec_spec (K_dep K_chk : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    (spec : PackedSpec) (x : List Bool)
    (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (cut : List ℕ) (hcut_lt : ∀ c ∈ cut, c < W.size)
    (hok : (buildDepTable K_dep K_chk (packedWidthR (spec.layout x) spec.D.pairs.length)
      W.code.1 cut).1 = true) :
    let Λ := spec.layout x
    let R := spec.D.pairs.length
    let r := packedWidthR Λ R
    let cnfs := allBranchCNFsOfSpec K_dep K_chk spec x W.code cut
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧ φ.numVars ≤ Λ.τ + 3 * cut.length) ∧
    ((packedFormula Λ spec.D (x[·]?)).eval
        (fun v => W.eval (fullInterpretation (k := 2)) (natToBitString r v) 0) = true ↔
      ∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1)) := by
  intro Λ R r cnfs
  let Cut : Finset (Fin W.size) := Finset.univ.filter fun j => j.val ∈ cut
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by
    simp only [Cut, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF := circuitCutCNF_width_and_vars K_dep K_chk hK1 hK W cut Cut hcut_iff false
  have hT := circuitCutCNF_width_and_vars K_dep K_chk hK1 hK W cut Cut hcut_iff true
  have heval : ∀ (y : BitString r) (target : Bool),
      W.eval (fullInterpretation (k := 2)) y 0 = target ↔
      ∃ z : Fin cut.length → Bool,
        (if target then circuitCutCNF K_dep K_chk r W.code cut true
          else circuitCutCNF K_dep K_chk r W.code cut false).eval
        (fun w => if hw : w < r then y ⟨w, hw⟩
          else if hwc : w - r < cut.length then z ⟨w - r, hwc⟩ else false) = true := by
    intro y target
    cases target
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        eval_eq_iff_exists_eval_circuitCutCNF K_dep K_chk hK1 hK W cut hcut_lt hok y false
    · simpa only [↓reduceIte] using
        eval_eq_iff_exists_eval_circuitCutCNF K_dep K_chk hK1 hK W cut hcut_lt hok y true
  obtain ⟨hbd, hequiv⟩ := allBranchCNFsFromTemplates_spec spec x hF hT
    (fun y => W.eval (fullInterpretation (k := 2)) y 0) heval
  refine ⟨hbd, hequiv.trans ⟨fun hunsat φ hφ hmem => hunsat φ hφ hmem.2,
    fun hnot φ hφ hsat => hnot φ hφ ⟨(hbd φ hφ).1, hsat⟩⟩⟩

private theorem computableInPolyTime_allBranchCNFsOfSpec (K_dep K_chk : ℕ) (spec : PackedSpec) :
    ComputableInPolyTime
      (fun p : (List Bool × FullCode) × List ℕ =>
        allBranchCNFsOfSpec K_dep K_chk spec p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encFullCode) (encList encNat)) (encList encCNF) := by
  open ComputableInPolyTime in
  let encIn := encProd (encProd encBits encFullCode) (encList encNat)
  have hx := (fst encBits encFullCode).comp (fst (encProd encBits encFullCode) (encList encNat))
  have hcode := (snd encBits encFullCode).comp (fst (encProd encBits encFullCode) (encList encNat))
  have hcut := snd (encProd encBits encFullCode) (encList encNat)
  have hr := (computableInPolyTime_packedWidthR spec).comp hx
  have hcnfF := (computableInPolyTime_circuitCutCNF K_dep K_chk).comp
    ((hr.prod hcode).prod (hcut.prod (const false)))
  have hcnfT := (computableInPolyTime_circuitCutCNF K_dep K_chk).comp
    ((hr.prod hcode).prod (hcut.prod (const true)))
  have hcutLen := (length encNat).comp hcut
  exact ((computableInPolyTime_allBranchCNFsFromTemplates spec).comp
    ((hx.prod (hcnfF.prod hcnfT)).prod hcutLen)).of_enc_eq fun _ => rfl

end CutBoundedCNFCompiler

/-! ### Part 5: `NTIME` simulation steps, CGIMPS16 Theorem 1(1), and `¬NSETH` treewidth bounds -/

section SimulationAndLowerBounds

open _root_.Turing _root_.Turing.MultiTapeTM Filter Cslib.Complexity.CookLevin.Quasilinear

/-- Strict polynomial-time partial decoder for the header `(W_code, cut)`. -/
private noncomputable def partialDecoderHeader :
    PartialDecoder (encProd encFullCode (encList encNat)) :=
  PartialDecoder.pair
    (PartialDecoder.pair
      (PartialDecoder.list
        (PartialDecoder.pair partialDecoderFullOp2
          (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat))))
      (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)))
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat))

/-- Witness gate budget `s_W x = c_W * (2 * |x| + 1 + widthR x + 1) + 2`. -/
private def witnessSizeBudget (spec : PackedSpec) (c_W : ℕ) (x : List Bool) : ℕ :=
  c_W * (2 * x.length + 1 + packedWidthR (spec.layout x) spec.D.pairs.length + 1) + 2

/-- Cut-size budget `(s_W x / D_cut) * C_cut`. -/
private def witnessCutBudget (spec : PackedSpec) (c_W C_cut D_cut : ℕ) (x : List Bool) : ℕ :=
  (witnessSizeBudget spec c_W x / D_cut) * C_cut

/-- Polynomial upper bound on the encoded header length `|encProd (W.code, cut)|`. -/
private def witnessHeaderCap (spec : PackedSpec) (c_W C_cut D_cut : ℕ) (x : List Bool) : ℕ :=
  let s := witnessSizeBudget spec c_W x
  let cap := witnessCutBudget spec c_W C_cut D_cut x
  let r := packedWidthR (spec.layout x) spec.D.pairs.length
  2 * ((s + 1) * (40 + 22 * (Nat.size (r + s) + 1))) + 1 +
    cap * (2 * (Nat.size s + 1) + 1)

/-- Decode a certificate header `hdr`, validate the full-binary witness circuit `W` and cut `cut`
against the size, cut-count, and dependency bounds, and compile all `poly(|x|)` branch CNFs. -/
private noncomputable def headerToCNFs (K_dep K_chk C_cut D_cut c_W : ℕ) (spec : PackedSpec)
    (x hdr : List Bool) : Option (List (CNF ℕ)) :=
  match partialDecoderHeader.decode hdr with
  | none => none
  | some (code, cut) =>
    let r := packedWidthR (spec.layout x) spec.D.pairs.length
    if codeCheck (fullSignature 2 Bool) r code.1 &&
        decide (code.2.length = 1) &&
        decide (code.2.getD 0 0 < r + code.1.length) &&
        decide (code.1.length ≤ witnessSizeBudget spec c_W x) &&
        decide (cut.length ≤ witnessCutBudget spec c_W C_cut D_cut x) &&
        cut.all (fun c => decide (c < code.1.length)) &&
        (buildDepTable K_dep K_chk r code.1 cut).1 then
      some (allBranchCNFsOfSpec K_dep K_chk spec x code cut)
    else none

private theorem validRawFullCode_iff (r : ℕ) (code : FullCode) :
    (codeCheck (fullSignature 2 Bool) r code.1 && decide (code.2.length = 1) &&
        decide (code.2.getD 0 0 < r + code.1.length)) = true ↔
      (Circuit.ofCode (σ := fullSignature 2 Bool) r 1 code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff]
  rcases code.2 with _ | ⟨a, _ | _⟩ <;> simp

private theorem computableInPolyTime_witnessBudgets (spec : PackedSpec) (c_W C_cut D_cut : ℕ) :
    ComputableInPolyTime (witnessSizeBudget spec c_W) encBits encUnary ∧
    ComputableInPolyTime (witnessCutBudget spec c_W C_cut D_cut) encBits encUnary ∧
    ComputableInPolyTime (witnessHeaderCap spec c_W C_cut D_cut) encBits encUnary := by
  open ComputableInPolyTime in
  have hlen : ComputableInPolyTime List.length encBits encUnary :=
    (encoding_length encBits).of_enc_eq fun _ => rfl
  have hr := (computableInPolyTime_packedWidthR spec)
  have hs : ComputableInPolyTime (witnessSizeBudget spec c_W) encBits encUnary :=
    unary_add' (unary_mul' (const c_W)
      (unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hlen) (const 1)) hr) (const 1)))
      (const 2)
  have hcut : ComputableInPolyTime (witnessCutBudget spec c_W C_cut D_cut) encBits encUnary :=
    unary_mul' ((unary_div_const D_cut).comp hs) (const C_cut)
  have hsz_rs := binary_size.comp (unary_to_binary.comp (unary_add' hr hs))
  have hsz_s := binary_size.comp (unary_to_binary.comp hs)
  have hpart1 := unary_mul' (unary_add' hs (const 1))
    (unary_add' (const 40) (unary_mul' (const 22) (unary_add' hsz_rs (const 1))))
  have hpart2 := unary_mul' hcut
    (unary_add' (unary_mul' (const 2) (unary_add' hsz_s (const 1))) (const 1))
  have hcap : ComputableInPolyTime (witnessHeaderCap spec c_W C_cut D_cut) encBits encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hpart1) (const 1)) hpart2
  exact ⟨hs, hcut, hcap⟩

private theorem computableInPolyTime_headerToCNFs (K_dep K_chk C_cut D_cut c_W : ℕ)
    (spec : PackedSpec) :
    ComputableInPolyTime (fun p : List Bool × List Bool =>
        headerToCNFs K_dep K_chk C_cut D_cut c_W spec p.1 p.2)
      (encProd encBits encBits) (encOption (encList encCNF)) := by
  open ComputableInPolyTime in
  let _ : Finite (fullSignature 2 Bool).Op := instFiniteFullOp2Bool
  let encP := encProd encBits encBits
  let H := FullCode × List ℕ
  let encH := encProd encFullCode (encList encNat)
  have hdec := partialDecoderHeader.computable.comp (snd encBits encBits)
  let Q := (List Bool × List Bool) × H
  let encQ := encProd encP encH
  have hxQ : ComputableInPolyTime (fun q : Q => q.1.1) encQ encBits :=
    (fst encBits encBits).comp (fst encP encH)
  have hH_Q := snd encP encH
  have hcodeQ : ComputableInPolyTime (fun q : Q => q.2.1) encQ encFullCode :=
    (fst encFullCode (encList encNat)).comp hH_Q
  have hcutQ : ComputableInPolyTime (fun q : Q => q.2.2) encQ (encList encNat) :=
    (snd encFullCode (encList encNat)).comp hH_Q
  have hgatesQ : ComputableInPolyTime (fun q : Q => q.2.1.1) encQ (encList encFullGate) :=
    (fst (encList encFullGate) (encList encNat)).comp hcodeQ
  have houtsQ : ComputableInPolyTime (fun q : Q => q.2.1.2) encQ (encList encNat) :=
    (snd (encList encFullGate) (encList encNat)).comp hcodeQ
  have hrQ := (computableInPolyTime_packedWidthR spec).comp hxQ
  have harity : ComputableInPolyTime (fullSignature 2 Bool).Arity encFullOp2 encNat :=
    of_finite _
  have hck := Circuits.computableInPolyTime_codeCheck harity hrQ hgatesQ
  have hlen1 := decide_eq' ((length encNat).comp houtsQ) (const 1)
  have hout0 := listGetD_binary (encA := encNat) 0 houtsQ (const 0)
  have hglen := (length encFullGate).comp hgatesQ
  have houtLt := binary_lt' hout0 (unary_to_binary.comp (unary_add' hrQ hglen))
  obtain ⟨hs_pt, hcut_pt, _⟩ := computableInPolyTime_witnessBudgets spec c_W C_cut D_cut
  have hszOk := unary_le' hglen (hs_pt.comp hxQ)
  have hcutLenOk := unary_le' ((length encNat).comp hcutQ) (hcut_pt.comp hxQ)
  have hcutLtOne : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encProd encUnary encNat) encBool :=
    binary_lt' (snd encUnary encNat) (unary_to_binary.comp (fst encUnary encNat))
  have hcutAllLt : ComputableInPolyTime (fun q : Q => q.2.2.all fun c =>
    decide (c < q.2.1.1.length))
      encQ encBool :=
    (bool_not.comp (decide_mem (mapWith (par := fun q : Q => q.2.1.1.length) (list :=
      fun q : Q => q.2.2)
      hcutLtOne hglen hcutQ) (const false))).of_enc_eq fun q =>
      congrArg encBool (by
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map,
          not_exists, not_and, Function.comp_apply]
        constructor
        · intro hall c hc hfalse
          exact absurd (of_decide_eq_true (hall c hc)) hfalse
        · intro hall c hc
          by_contra h
          exact hall c hc (fun hlt => h (decide_eq_true hlt)))
  have hdepOk := (fst encBool (encList (encList encNat))).comp
    ((computableInPolyTime_buildDepTable K_dep K_chk).comp ((hrQ.prod hgatesQ).prod hcutQ))
  have hokAll := bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hck hlen1)
    houtLt) hszOk) hcutLenOk) hcutAllLt) hdepOk
  have hcnfs := (computableInPolyTime_allBranchCNFsOfSpec K_dep K_chk spec).comp
    ((hxQ.prod hcodeQ).prod hcutQ)
  let bodyFn (p : List Bool × List Bool) (hc : H) : Option (List (CNF ℕ)) :=
    let r := packedWidthR (spec.layout p.1) spec.D.pairs.length
    if (codeCheck (fullSignature 2 Bool) r hc.1.1 &&
        decide (hc.1.2.length = 1) &&
        decide (hc.1.2.getD 0 0 < r + hc.1.1.length) &&
        decide (hc.1.1.length ≤ witnessSizeBudget spec c_W p.1) &&
        decide (hc.2.length ≤ witnessCutBudget spec c_W C_cut D_cut p.1) &&
        hc.2.all (fun c => decide (c < hc.1.1.length)) &&
        (buildDepTable K_dep K_chk r hc.1.1 hc.2).1) then
      some (allBranchCNFsOfSpec K_dep K_chk spec p.1 hc.1 hc.2)
    else none
  have hbody : ComputableInPolyTime (fun q : (List Bool × List Bool) × H => bodyFn q.1 q.2)
      (encProd encP encH) (encOption (encList encCNF)) :=
    (hokAll.ite ((optionSome (encList encCNF)).comp hcnfs) (const none)).of_enc_eq fun q =>
      congrArg (encOption (encList encCNF)) (by simp only [bodyFn, Function.comp_apply])
  exact (hdec.optionElimWithInput (const none) hbody).of_enc_eq fun p => by
    dsimp only [headerToCNFs, Function.comp_apply]
    cases h : partialDecoderHeader.decode p.2 with
    | none => rfl
    | some hc =>
      rcases hc with ⟨code, cut⟩
      simp only [Option.elim_some, bodyFn]

private theorem headerToCNFs_spec (K_dep K_chk C_cut D_cut c_W : ℕ)
    (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk) (spec : PackedSpec) (x : List Bool) :
    (∀ hdr cnfs, headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs →
      (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ K_chk + 1) ∧
        φ.numVars ≤ (spec.layout x).τ + 3 * witnessCutBudget spec c_W C_cut D_cut x) ∧
      ((∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1)) →
        (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)) ∧
    (∀ (W : Circuit (fullSignature 2 Bool)
          (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
        (Cut : Finset (Fin W.size)),
      W.size ≤ witnessSizeBudget spec c_W x →
      Cut.card ≤ witnessCutBudget spec c_W C_cut D_cut x →
      (∀ w : Wire (packedWidthR (spec.layout x) spec.D.pairs.length) W.size,
        (residualWireDep W Cut w).card ≤ K_dep) →
      (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk) →
      (packedFormula (spec.layout x) spec.D (x[·]?)).eval
        (fun v => W.eval (fullInterpretation (k := 2))
          (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true →
      ∃ hdr cnfs, hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x ∧
        headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs ∧
        ∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1)) := by
  constructor
  · intro hdr cnfs hsome
    unfold headerToCNFs at hsome
    rcases hdec : partialDecoderHeader.decode hdr with _ | ⟨code, cut⟩
    · simp only [hdec] at hsome; cases hsome
    · simp only [hdec] at hsome
      split_ifs at hsome with hcond
      obtain rfl := Option.some.inj hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨hck, hlen1⟩, houtLt⟩, hsz⟩, hcutLen⟩, hcutAll⟩, hdepOk⟩
      have hisSome :
          (Circuit.ofCode (σ := fullSignature 2 Bool)
            (packedWidthR (spec.layout x) spec.D.pairs.length) 1 code).isSome = true :=
        (validRawFullCode_iff (packedWidthR (spec.layout x) spec.D.pairs.length) code).mp
          (by simp only [hck, hlen1, houtLt, decide_true, Bool.and_self])
      obtain ⟨W, hof⟩ := Option.isSome_iff_exists.mp hisSome
      have hcode_eq : W.code = code := Circuit.code_of_ofCode_eq_some hof
      subst hcode_eq
      have hlen_W : W.code.1.length = W.size := Circuit.length_code_fst W
      have hcut_lt : ∀ c ∈ cut, c < W.size := fun c hc => hlen_W ▸ hcutAll c hc
      obtain ⟨hbd, hequiv⟩ :=
        allBranchCNFsOfSpec_spec K_dep K_chk hK1 hK spec x W cut hcut_lt hdepOk
      refine ⟨fun φ hφ => ⟨(hbd φ hφ).1, (hbd φ hφ).2.trans (by omega)⟩, fun hno => ?_⟩
      exact ⟨fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0, hequiv.mpr hno⟩
  · intro W Cut hW_sz hCut_card hres_bd hchk_bd hsat
    let cut : List ℕ := Cut.toList.map Fin.val
    have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by
      simp only [cut, List.mem_map, Finset.mem_toList]
      exact ⟨fun ⟨k, hk, hkj⟩ => (Fin.ext hkj) ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
    have hcut_len : cut.length = Cut.card := by simp [cut]
    have hcut_lt : ∀ c ∈ cut, c < W.size := by
      intro c hc
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
      exact j.isLt
    have hlen_W : W.code.1.length = W.size := Circuit.length_code_fst W
    have hdep_ok :
        (buildDepTable K_dep K_chk (packedWidthR (spec.layout x) spec.D.pairs.length)
          W.code.1 cut).1 = true :=
      (buildDepTable_spec K_dep K_chk hK1 hK W cut Cut hcut_iff).2.2.1.mpr ⟨hres_bd, hchk_bd⟩
    let hdr : List Bool := encProd encFullCode (encList encNat) (W.code, cut)
    have hhdr_len : hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x := by
      have h1 := length_encCode_fullOp2_le W hW_sz
      have h2 : (encList encNat cut).length ≤
          witnessCutBudget spec c_W C_cut D_cut x *
            (2 * (Nat.size (witnessSizeBudget spec c_W x) + 1) + 1) := by
        refine (length_encList_le encNat cut (b := Nat.size (witnessSizeBudget spec c_W x) + 1)
          fun c hc => ?_).trans (Nat.mul_le_mul_right _ (hcut_len.trans_le hCut_card))
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size ((hcut_lt c hc).le.trans hW_sz)).trans (Nat.le_succ _)
      dsimp only [hdr, witnessHeaderCap, encFullCode]
      rw [length_encProd]
      dsimp only
      omega
    have hvalCode :
        (codeCheck (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length)
            W.code.1 &&
          decide (W.code.2.length = 1) &&
          decide (W.code.2.getD 0 0 <
            packedWidthR (spec.layout x) spec.D.pairs.length + W.code.1.length)) = true :=
      (validRawFullCode_iff (packedWidthR (spec.layout x) spec.D.pairs.length) W.code).mpr
        (by simp [Circuit.ofCode_code])
    have hsome : headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr =
        some (allBranchCNFsOfSpec K_dep K_chk spec x W.code cut) := by
      unfold headerToCNFs
      rw [partialDecoderHeader.decode_enc (W.code, cut)]
      have hcond :
          (codeCheck (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length)
              W.code.1 &&
            decide (W.code.2.length = 1) &&
            decide (W.code.2.getD 0 0 <
              packedWidthR (spec.layout x) spec.D.pairs.length + W.code.1.length) &&
            decide (W.code.1.length ≤ witnessSizeBudget spec c_W x) &&
            decide (cut.length ≤ witnessCutBudget spec c_W C_cut D_cut x) &&
            cut.all (fun c => decide (c < W.code.1.length)) &&
            (buildDepTable K_dep K_chk (packedWidthR (spec.layout x) spec.D.pairs.length)
              W.code.1 cut).1) = true := by
        simp only [hvalCode, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨hlen_W.trans_le hW_sz, hcut_len.trans_le hCut_card⟩,
          fun c hc => hlen_W ▸ hcut_lt c hc⟩, hdep_ok⟩
      simp only [hcond, ↓reduceIte]
    exact ⟨hdr, allBranchCNFsOfSpec K_dep K_chk spec x W.code cut, hhdr_len, hsome,
      (allBranchCNFsOfSpec_spec K_dep K_chk hK1 hK spec x W cut hcut_lt hdep_ok).2.mp hsat⟩

/-! #### Linear-time stream verifier over `List (CNF ℕ)` against a framed certificate stream -/

private def verifyStreamStep (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (st : Bool × List Bool) (φ : CNF ℕ) : Bool × List Bool :=
  if st.1 then
    let u := undelimit st.2
    if u.length = ℓ_u φ then
      if V_u (φ, u) then (true, dropDelimited st.2) else (false, [])
    else (false, [])
  else (false, [])

private theorem verifyStreamStep_length_le (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (st : Bool × List Bool) (φ : CNF ℕ) :
    (verifyStreamStep ℓ_u V_u st φ).2.length ≤ st.2.length := by
  dsimp only [verifyStreamStep]
  split_ifs
  · exact length_dropDelimited_le st.2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem foldl_verifyStreamStep_length_le (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (st : Bool × List Bool) :
    (cnfs.foldl (verifyStreamStep ℓ_u V_u) st).2.length ≤ st.2.length := by
  induction cnfs generalizing st with
  | nil => exact le_rfl
  | cons φ rest ih =>
    rw [List.foldl_cons]
    exact (ih _).trans (verifyStreamStep_length_le ℓ_u V_u st φ)

private theorem foldl_verifyStreamStep_sound (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (st : Bool × List Bool)
    (h : (cnfs.foldl (verifyStreamStep ℓ_u V_u) st).1 = true) :
    st.1 = true ∧ ∀ φ ∈ cnfs, ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true := by
  induction cnfs generalizing st with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons φ rest ih =>
    rw [List.foldl_cons] at h
    obtain ⟨hstep, hrest⟩ := ih _ h
    dsimp only [verifyStreamStep] at hstep
    split_ifs at hstep with h1 h2 h3
    refine ⟨h1, fun ψ hψ => ?_⟩
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨undelimit st.2, h2, h3⟩
    · exact hrest ψ hψ'

private theorem foldl_verifyStreamStep_complete (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (certs : CNF ℕ → List Bool)
    (hcerts : ∀ φ ∈ cnfs, (certs φ).length = ℓ_u φ ∧ V_u (φ, certs φ) = true) (pad : List Bool) :
    (cnfs.foldl (verifyStreamStep ℓ_u V_u)
      (true, cnfs.flatMap (fun φ => delimit (certs φ)) ++ pad)).1 = true := by
  induction cnfs with
  | nil => rfl
  | cons φ rest ih =>
    rw [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    obtain ⟨hlen, hV⟩ := hcerts φ List.mem_cons_self
    have hstep : verifyStreamStep ℓ_u V_u
        (true, delimit (certs φ) ++ (rest.flatMap (fun ψ => delimit (certs ψ)) ++ pad)) φ =
        (true, rest.flatMap (fun ψ => delimit (certs ψ)) ++ pad) := by
      simp only [verifyStreamStep, ↓reduceIte, undelimit_delimit_append, hlen, hV,
        dropDelimited_delimit_append]
    rw [hstep]
    exact ih fun ψ hψ => hcerts ψ (List.mem_cons_of_mem φ hψ)

/-- All bit strings of length at most `k`, used for the finite lookup table below threshold `M₀`. -/
private def allBitStringsLe : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    [] :: ((allBitStringsLe k).map (false :: ·) ++ (allBitStringsLe k).map (true :: ·))

private theorem mem_allBitStringsLe_of_length_le :
    ∀ {k : ℕ} {x : List Bool}, x.length ≤ k → x ∈ allBitStringsLe k
  | 0, [], _ => by simp [allBitStringsLe]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], _ => by simp [allBitStringsLe]
  | k + 1, false :: xs, h => by
    simp only [allBitStringsLe, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inl ⟨xs, mem_allBitStringsLe_of_length_le (by simpa using h), rfl⟩)
  | k + 1, true :: xs, h => by
    simp only [allBitStringsLe, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr (Or.inr ⟨xs, mem_allBitStringsLe_of_length_le (by simpa using h), rfl⟩)

private theorem computableInPolyTime_any_eq :
    ∀ L : List (List Bool),
      ComputableInPolyTime (fun x : List Bool => L.any fun y => decide (x = y)) encBits encBool
  | [] => (ComputableInPolyTime.const false).of_enc_eq fun _ => rfl
  | y :: ys =>
    ((ComputableInPolyTime.decide_eq' ComputableInPolyTime.id'
        (ComputableInPolyTime.const y)).ite
      (ComputableInPolyTime.const true)
      (computableInPolyTime_any_eq ys)).of_enc_eq fun x =>
      congrArg encBool (by
        simp only [List.any_cons, decide_eq_true_eq]
        by_cases h : x = y <;> simp [h])

private theorem computableInO_space_le_time {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {T S : α → ℕ}
    (h : ComputableInO f encIn encOut T S) : ComputableInO f encIn encOut T T := by
  obtain ⟨c, hts, _⟩ := h
  obtain ⟨k, hlin⟩ := hts.exists_space_linear
  refine ComputableInO.of_bounds hlin ((k + 1) * c + k + 1)
    (fun a => Nat.mul_le_mul_right _ (by nlinarith))
    (fun a => by
      have h1 : k * (c * (T a + 1)) + k ≤ (k * c + k) * (T a + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (by nlinarith)))
    fun a => (hlin.length_le a).trans (Nat.mul_le_mul_right _ (by nlinarith))

/-- Guarded header decoding + branch CNF compilation on `(x, w)`. -/
private noncomputable def optCnfsOfHeader (K_dep K_chk C_cut D_cut c_W : ℕ) (spec : PackedSpec)
    (p : List Bool × List Bool) : Option (List (CNF ℕ)) :=
  if (undelimit p.2).length ≤ witnessHeaderCap spec c_W C_cut D_cut p.1 then
    headerToCNFs K_dep K_chk C_cut D_cut c_W spec p.1 (undelimit p.2)
  else none

/-- Full stream verifier on `(x, w)`: check header validity and verify every branch CNF against
framed certificates streamed from `dropFrame w`. -/
private noncomputable def verifyHeaderAndStream (K_dep K_chk C_cut D_cut c_W : ℕ)
    (spec : PackedSpec)
    (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool) (p : List Bool × List Bool) : Bool :=
  if (optCnfsOfHeader K_dep K_chk C_cut D_cut c_W spec p).isSome then
    (((optCnfsOfHeader K_dep K_chk C_cut D_cut c_W spec p).getD []).foldl
      (verifyStreamStep ℓ_u V_u) (true, dropDelimited p.2)).1
  else false

attribute [local irreducible] ComputableInO in
private theorem computableInO_verifyStreamStep
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool}
    {Tℓ Sℓ : CNF ℕ → ℕ} {Tv Sv : CNF ℕ × List Bool → ℕ}
    (hℓ_u : ComputableInO ℓ_u encCNF encUnary Tℓ Sℓ)
    (hV_u : ComputableInO V_u (encProd encCNF encBits) encBool Tv Sv) :
    ∃ K_st : ℕ,
      ComputableInO (fun q : (Bool × List Bool) × CNF ℕ => verifyStreamStep ℓ_u V_u q.1 q.2)
        (encProd (encProd encBool encBits) encCNF) (encProd encBool encBits)
        (fun q => K_st * (q.1.2.length + (encCNF q.2).length + Tℓ q.2 + ℓ_u q.2 +
          (if (undelimit q.1.2).length = ℓ_u q.2 then Tv (q.2, undelimit q.1.2) else 0) + 1))
        (fun q => K_st * (q.1.2.length + (encCNF q.2).length + Tℓ q.2 + ℓ_u q.2 +
          (if (undelimit q.1.2).length = ℓ_u q.2 then Tv (q.2, undelimit q.1.2) else 0) + 1)) := by
  let St := Bool × List Bool
  let encSt := encProd encBool encBits
  let StepIn := St × CNF ℕ
  let encStep := encProd encSt encCNF
  have hst := ComputableInO.fst encSt encCNF
  have hφ := ComputableInO.snd encSt encCNF
  have hacc := (ComputableInO.fst encBool encBits).comp_linear hst
  have hrest := (ComputableInO.snd encBool encBits).comp_linear hst
  have hu : ComputableInO (fun q : StepIn => undelimit q.1.2) encStep encBits
      (fun q => (encStep q).length) (fun q => (encStep q).length) := by
    refine ((ComputableInO.of_linear (.of_undelimit (f := undelimit) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hrest).mono 2 (fun q => ?_) (fun q => ?_) <;>
    · have h1 := length_le_encProd_left encSt encCNF q
      have h2 := length_le_encProd_right encBool encBits q.1
      dsimp only [encStep, encSt, Function.comp_apply] at h1 h2 ⊢
      simp only [encBits_apply] at h2 ⊢; omega
  have hdrop : ComputableInO (fun q : StepIn => dropDelimited q.1.2) encStep encBits
      (fun q => (encStep q).length) (fun q => (encStep q).length) := by
    refine ((ComputableInO.of_linear (.of_dropDelimited (f := dropDelimited) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hrest).mono 2 (fun q => ?_) (fun q => ?_) <;>
    · have h1 := length_le_encProd_left encSt encCNF q
      have h2 := length_le_encProd_right encBool encBits q.1
      dsimp only [encStep, encSt, Function.comp_apply] at h1 h2 ⊢
      simp only [encBits_apply] at h2 ⊢; omega
  have huLenBin := ComputableInO.lengthNat.comp hu
  have hℓ_u_lin : ComputableInO ℓ_u encCNF encUnary Tℓ Tℓ := computableInO_space_le_time hℓ_u
  have hV_u_lin : ComputableInO V_u (encProd encCNF encBits) encBool Tv Tv :=
    computableInO_space_le_time hV_u
  have hℓBin := ComputableInO.unaryToNat.comp (hℓ_u_lin.comp hφ)
  have heqNat_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)
  obtain ⟨Teq, Seq, hTeq, hSeq, heqNatO⟩ := heqNat_pt.exists_computableInO
  obtain ⟨Ceq_t, deq_t, hTeq_le⟩ := hTeq.exists_le
  obtain ⟨Ceq_s, deq_s, hSeq_le⟩ := hSeq.exists_le
  let D_eq := max deq_t deq_s
  obtain ⟨C_sz_eq, hC_sz_eq⟩ := exists_pow_length_encNat_le D_eq
  let K_eq := (Ceq_t + Ceq_s) * (3 ^ D_eq * C_sz_eq)
  have hTeq_lin (a b : ℕ) : Teq (a, b) ≤ K_eq * (a + b + 1) ∧ Seq (a, b) ≤ K_eq * (a + b + 1) := by
    have hpair : (encProd encNat encNat (a, b)).length + 1 ≤
        3 * ((encNat (max a b)).length + 1) := by
      have ha : (encNat a).length ≤ (encNat (max a b)).length := by
        simp only [length_encNat_eq_size]; exact Nat.size_le_size (le_max_left a b)
      have hb : (encNat b).length ≤ (encNat (max a b)).length := by
        simp only [length_encNat_eq_size]; exact Nat.size_le_size (le_max_right a b)
      rw [length_encProd]; dsimp only; omega
    have hpow : ((encProd encNat encNat (a, b)).length + 1) ^ D_eq ≤
        3 ^ D_eq * C_sz_eq * (a + b + 1) := by
      calc ((encProd encNat encNat (a, b)).length + 1) ^ D_eq
          ≤ (3 * ((encNat (max a b)).length + 1)) ^ D_eq := Nat.pow_le_pow_left hpair D_eq
        _ = 3 ^ D_eq * ((encNat (max a b)).length + 1) ^ D_eq := Nat.mul_pow _ _ _
        _ ≤ 3 ^ D_eq * (C_sz_eq * (max a b + 1)) := Nat.mul_le_mul_left _ (hC_sz_eq (max a b))
        _ = 3 ^ D_eq * C_sz_eq * (max a b + 1) := by ring
        _ ≤ 3 ^ D_eq * C_sz_eq * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
    have h1 := (hTeq_le (a, b)).trans (Nat.mul_le_mul (Nat.le_add_right Ceq_t Ceq_s)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left deq_t deq_s)))
    have h2 := (hSeq_le (a, b)).trans (Nat.mul_le_mul (Nat.le_add_left Ceq_s Ceq_t)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right deq_t deq_s)))
    exact ⟨h1.trans ((Nat.mul_le_mul_left _ hpow).trans_eq (by dsimp [K_eq]; ring)),
      h2.trans ((Nat.mul_le_mul_left _ hpow).trans_eq (by dsimp [K_eq]; ring))⟩
  have hlenEq := heqNatO.comp (huLenBin.prod hℓBin)
  have hVrun := hV_u_lin.comp (hφ.prod hu)
  have hnextT := (ComputableInO.const (encMid := encBool) true).prod hdrop
  have hfail : ComputableInO (fun _ : StepIn => (false, ([] : List Bool))) encStep encSt
      (fun q => (encStep q).length) (fun q => (encStep q).length) :=
    ComputableInO.const (false, ([] : List Bool))
  have hstepO := (hacc.ite (hlenEq.ite (hVrun.ite hnextT hfail) hfail) hfail).of_enc_eq
    (g := fun q : StepIn => verifyStreamStep ℓ_u V_u q.1 q.2)
    fun q =>
      congrArg encSt (by simp only [verifyStreamStep, decide_eq_true_eq, Function.comp_apply])
  refine ⟨K_eq + 50, hstepO.mono_le (fun q => ?_) (fun q => ?_)⟩
  all_goals
    have hstep_len : (encStep q).length = 2 * q.1.2.length + (encCNF q.2).length + 7 := by
      dsimp only [encStep, encSt]
      rw [length_encProd, length_encProd]
      simp only [encBool_apply, List.length_singleton, encBits_apply]
      omega
    have hunf_le : (undelimit q.1.2).length ≤ q.1.2.length := length_undelimit_le q.1.2
    have hpair_eq : (encProd encSt encCNF q).length = (encStep q).length := rfl
    have ⟨hTeq_q, hSeq_q⟩ := hTeq_lin (undelimit q.1.2).length (ℓ_u q.2)
    have hTeq_q' : Teq ((undelimit q.1.2).length, ℓ_u q.2) ≤ K_eq * (q.1.2.length + ℓ_u q.2 + 1) :=
      hTeq_q.trans (Nat.mul_le_mul_left K_eq (by omega))
    have hSeq_q' : Seq ((undelimit q.1.2).length, ℓ_u q.2) ≤ K_eq * (q.1.2.length + ℓ_u q.2 + 1) :=
      hSeq_q.trans (Nat.mul_le_mul_left K_eq (by omega))
    dsimp only [Function.comp_apply]
    rw [hpair_eq]
    simp only [decide_eq_true_eq]
    split_ifs <;> nlinarith only [hstep_len, hunf_le, hTeq_q', hSeq_q']

attribute [local irreducible] ComputableInO in
private theorem computableInO_verifyHeaderAndStream
    (spec : PackedSpec)
    (K_dep K_chk C_cut D_cut c_W : ℕ) (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk)
    {δ : ℝ} (hδ : 0 ≤ δ) {e_u c_u : ℕ}
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool}
    {Tℓ Sℓ : CNF ℕ → ℕ} {Tv Sv : CNF ℕ × List Bool → ℕ}
    (hℓ_u : ComputableInO ℓ_u encCNF encUnary Tℓ Sℓ)
    (hV_u : ComputableInO V_u (encProd encCNF encBits) encBool Tv Sv)
    (ht_u : ∀ (a : CNF ℕ) (w : List Bool), w.length = ℓ_u a →
      ((encCNF a).length + Tℓ a + Tv (a, w) : ℝ) ≤
        c_u * (2 ^ (δ * (a.numVars : ℝ)) * (((encCNF a).length : ℝ) + 1) ^ e_u) + c_u) :
    ∃ (Ccap_v dcap_v c_ℓ_len C_ver : ℕ) (E_max P_ver : ℕ → ℕ)
      (T_ver S_ver : List Bool × List Bool → ℕ),
      PolynomiallyBounded E_max ∧
      (∀ {a b}, a ≤ b → E_max a ≤ E_max b) ∧
      PolynomiallyBounded P_ver ∧
      (∀ {a b}, a ≤ b → P_ver a ≤ P_ver b) ∧
      (∀ x, witnessHeaderCap spec c_W C_cut D_cut x ≤ Ccap_v * (x.length + 1) ^ dcap_v) ∧
      (∀ x hdr cnfs, hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x →
        headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs →
        (encList encCNF cnfs).length ≤ E_max x.length) ∧
      (∀ x hdr cnfs, hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x →
        headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs →
        ∀ φ ∈ cnfs, ℓ_u φ ≤ c_ℓ_len *
          (⌈(c_u : ℝ) *
            ((2 : ℝ) ^ (δ *
              (((spec.layout x).τ + 3 * witnessCutBudget spec c_W C_cut D_cut x : ℕ) : ℝ)) *
            ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊ + 1)) ∧
      ComputableInO (verifyHeaderAndStream K_dep K_chk C_cut D_cut c_W spec ℓ_u V_u)
        (encProd encBits encBits) encBool T_ver S_ver ∧
      (∀ p : List Bool × List Bool,
        T_ver p ≤ P_ver p.1.length + C_ver * (E_max p.1.length + 1) *
          (p.2.length + E_max p.1.length +
            ⌈(c_u : ℝ) *
              ((2 : ℝ) ^ (δ *
                (((spec.layout p.1).τ + 3 * witnessCutBudget spec c_W C_cut D_cut p.1 : ℕ) : ℝ)) *
              ((E_max p.1.length : ℝ) + 1) ^ e_u) + c_u⌉₊ + 1)) := by
  obtain ⟨c_ℓ_len, hℓ_len⟩ := hℓ_u.length_le_time
  have hcomp_hdr := computableInPolyTime_headerToCNFs K_dep K_chk C_cut D_cut c_W spec
  obtain ⟨Th, Sh, hTh, _, hhdrO⟩ := hcomp_hdr.exists_computableInO
  obtain ⟨Ch_t, dh_t, hTh_le⟩ := hTh.exists_le
  obtain ⟨_, d_out, hdeg_hdr⟩ := hcomp_hdr.exists_degree
  obtain ⟨Ch_o, hCh_o⟩ := hdeg_hdr.2
  obtain ⟨_, _, hcap_pt⟩ := computableInPolyTime_witnessBudgets spec c_W C_cut D_cut
  obtain ⟨Tcap, Scap, hTcap, _, hcapO⟩ := hcap_pt.exists_computableInO
  obtain ⟨Ccap_t, dcap_t, hTcap_le⟩ := hTcap.exists_le
  obtain ⟨Ccap_v, dcap_v, hcap_val⟩ := hcap_pt.polyBounded.exists_le
  obtain ⟨K_st, hstepO⟩ := computableInO_verifyStreamStep hℓ_u hV_u
  let encXW := encProd encBits encBits
  let encSt := encProd encBool encBits
  have hxXW := ComputableInO.fst encBits encBits
  have hwXW := ComputableInO.snd encBits encBits
  have hhdrXW : ComputableInO (fun p : List Bool × List Bool => undelimit p.2) encXW encBits
      (fun p => (encXW p).length) (fun p => (encXW p).length) := by
    refine ((ComputableInO.of_linear (.of_undelimit (f := undelimit) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hwXW).mono 2 (fun p => ?_) (fun p => ?_) <;>
    · have h1 := length_le_encProd_right encBits encBits p
      dsimp only [encXW] at h1 ⊢
      simp only [encBits_apply] at h1 ⊢; omega
  have hustrXW : ComputableInO (fun p : List Bool × List Bool => dropDelimited p.2) encXW encBits
      (fun p => (encXW p).length) (fun p => (encXW p).length) := by
    refine ((ComputableInO.of_linear (.of_dropDelimited (f := dropDelimited) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hwXW).mono 2 (fun p => ?_) (fun p => ?_) <;>
    · have h1 := length_le_encProd_right encBits encBits p
      dsimp only [encXW] at h1 ⊢
      simp only [encBits_apply] at h1 ⊢; omega
  have hhdrLenBin := ComputableInO.lengthNat.comp hhdrXW
  have hcapBin := ComputableInO.unaryToNat.comp (hcapO.comp hxXW)
  have hleNat_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool :=
    ComputableInPolyTime.binary_le' (ComputableInPolyTime.fst encNat encNat)
      (ComputableInPolyTime.snd encNat encNat)
  obtain ⟨Tle, Sle, hTle, _, hleNatO⟩ := hleNat_pt.exists_computableInO
  obtain ⟨Cle_t, dle_t, hTle_le⟩ := hTle.exists_le
  obtain ⟨C_sz_le, hC_sz_le⟩ := exists_pow_length_encNat_le dle_t
  let K_le := Cle_t * (3 ^ dle_t * C_sz_le)
  have hTle_lin (a b : ℕ) : Tle (a, b) ≤ K_le * (a + b + 1) := by
    have hpair : (encProd encNat encNat (a, b)).length + 1 ≤
        3 * ((encNat (max a b)).length + 1) := by
      have ha : (encNat a).length ≤ (encNat (max a b)).length := by
        simp only [length_encNat_eq_size]; exact Nat.size_le_size (le_max_left a b)
      have hb : (encNat b).length ≤ (encNat (max a b)).length := by
        simp only [length_encNat_eq_size]; exact Nat.size_le_size (le_max_right a b)
      rw [length_encProd]; dsimp only; omega
    calc Tle (a, b)
        ≤ Cle_t * ((encProd encNat encNat (a, b)).length + 1) ^ dle_t := hTle_le (a, b)
      _ ≤ Cle_t * (3 * ((encNat (max a b)).length + 1)) ^ dle_t :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair dle_t)
      _ = Cle_t * (3 ^ dle_t * ((encNat (max a b)).length + 1) ^ dle_t) := by rw [Nat.mul_pow]
      _ ≤ Cle_t * (3 ^ dle_t * (C_sz_le * (max a b + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hC_sz_le (max a b)))
      _ = K_le * (max a b + 1) := by dsimp [K_le]; ring
      _ ≤ K_le * (a + b + 1) := Nat.mul_le_mul_left _ (by omega)
  have hhdrOk := hleNatO.comp (hhdrLenBin.prod hcapBin)
  let optCnfs := optCnfsOfHeader K_dep K_chk C_cut D_cut c_W spec
  have hoptCnfsO := (hhdrOk.ite (hhdrO.comp (hxXW.prod hhdrXW))
    (ComputableInO.const (encMid := encOption (encList encCNF)) none)).of_enc_eq
    (g := optCnfs) fun p =>
    congrArg (encOption (encList encCNF))
      (by simp only [optCnfs, optCnfsOfHeader, decide_eq_true_eq, Function.comp_apply])
  have hisSomeO := (ComputableInDegree.isSome (encList encCNF)).inO_one.comp hoptCnfsO
  have hoptGetD_pt : ComputableInPolyTime (fun o : Option (List (CNF ℕ)) => o.getD [])
      (encOption (encList encCNF)) (encList encCNF) :=
    (ComputableInPolyTime.id'.optionElimWithInput (body := fun _ cs => cs)
      (ComputableInPolyTime.const [])
      (ComputableInPolyTime.snd (encOption (encList encCNF)) (encList encCNF))).of_enc_eq fun o =>
      congrArg (encList encCNF) (by cases o <;> rfl)
  obtain ⟨Toe, Soe, hToe, _, hoptGetDO⟩ := hoptGetD_pt.exists_computableInO
  obtain ⟨Coe_t, doe_t, hToe_le⟩ := hToe.exists_le
  have hcnfsO := hoptGetDO.comp hoptCnfsO
  let H_poly (n : ℕ) : ℕ := 2 * n + 1 + Ccap_v * (n + 1) ^ dcap_v
  let E_max (n : ℕ) : ℕ := Ch_o * (H_poly n + 1) ^ d_out + 1
  let V_max (x : List Bool) : ℕ := (spec.layout x).τ + 3 * witnessCutBudget spec c_W C_cut D_cut x
  let T_unsat (x : List Bool) : ℕ :=
    ⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊
  have hH_mono {a b : ℕ} (hab : a ≤ b) : H_poly a ≤ H_poly b := by
    dsimp only [H_poly]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dcap_v
    nlinarith
  have hE_mono {a b : ℕ} (hab : a ≤ b) : E_max a ≤ E_max b := by
    dsimp only [E_max]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right (hH_mono hab) 1) d_out
    nlinarith
  have hH_poly : PolynomiallyBounded H_poly := by dsimp only [H_poly]; fun_prop
  have hE_poly : PolynomiallyBounded E_max := by dsimp only [E_max]; fun_prop
  have hcap_le_x (x : List Bool) :
      witnessHeaderCap spec c_W C_cut D_cut x ≤ Ccap_v * (x.length + 1) ^ dcap_v := by
    simpa only [encBits_apply] using hcap_val x
  have hhdr_enc_le (x hdr : List Bool)
      (hle : hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x) :
      (encProd encBits encBits (x, hdr)).length ≤ H_poly x.length := by
    have hc := hcap_le_x x
    rw [length_encProd]; dsimp only [H_poly]; simp only [encBits_apply]; omega
  have hhdr_cnfs_enc (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x)
      (hsome : headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs) :
      (encList encCNF cnfs).length ≤ E_max x.length := by
    have h1 : (encOption (encList encCNF) (some cnfs)).length ≤
        Ch_o * ((encProd encBits encBits (x, hdr)).length + 1) ^ d_out := by
      rw [← hsome]; exact hCh_o (x, hdr)
    have h2 := hhdr_enc_le x hdr hle
    have h3 : (encOption (encList encCNF) (some cnfs)).length ≤
      Ch_o * (H_poly x.length + 1) ^ d_out :=
      h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d_out))
    rw [encOption_some, List.length_cons] at h3
    dsimp only [E_max]; omega
  have hopt_enc_bd (p : List Bool × List Bool) :
      (encOption (encList encCNF) (optCnfs p)).length ≤ E_max p.1.length := by
    dsimp only [optCnfs, optCnfsOfHeader]
    split_ifs with hle
    · have h1 : (encOption (encList encCNF)
          (headerToCNFs K_dep K_chk C_cut D_cut c_W spec p.1 (undelimit p.2))).length ≤
          Ch_o * ((encProd encBits encBits (p.1, undelimit p.2)).length + 1) ^ d_out :=
        hCh_o (p.1, undelimit p.2)
      have h2 := hhdr_enc_le p.1 (undelimit p.2) hle
      exact (h1.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) d_out))).trans
        (by dsimp only [E_max]; omega)
    · simp [encOption_none, E_max]
  have hcnfs_enc_bd (p : List Bool × List Bool) :
      (encList encCNF ((optCnfs p).getD [])).length ≤ E_max p.1.length := by
    have h := hopt_enc_bd p
    cases hc : optCnfs p with
    | none => simp [encList_nil, E_max]
    | some cs => rw [hc, encOption_some, List.length_cons] at h; simp only [Option.getD_some]; omega
  have hT_unsat_hdr (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x)
      (hsome : headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs)
      (φ : CNF ℕ) (hφ : φ ∈ cnfs) (u : List Bool) (hu : u.length = ℓ_u φ) :
      (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤ T_unsat x := by
    have hspec := (headerToCNFs_spec K_dep K_chk C_cut D_cut c_W hK1 hK spec x).1 hdr cnfs hsome
    have hnv : φ.numVars ≤ V_max x := (hspec.1 φ hφ).2
    have hlen_φ : (encCNF φ).length ≤ E_max x.length :=
      (length_le_encList_of_mem encCNF hφ).trans (hhdr_cnfs_enc x hdr cnfs hle hsome)
    have htR := ht_u φ u hu
    have hmono : (c_u : ℝ) *
      ((2 : ℝ) ^ (δ * (φ.numVars : ℝ)) * (((encCNF φ).length : ℝ) + 1) ^ e_u) + c_u ≤
        (c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) + c_u := by
      have hnvR : (φ.numVars : ℝ) ≤ (V_max x : ℝ) := by exact_mod_cast hnv
      have hlenR : ((encCNF φ).length : ℝ) ≤ (E_max x.length : ℝ) := by exact_mod_cast hlen_φ
      have h12 : (1 : ℝ) ≤ 2 := by norm_num
      gcongr
    have hR : (((encCNF φ).length + Tℓ φ + Tv (φ, u) : ℕ) : ℝ) ≤ (T_unsat x : ℝ) := by
      have h1 : (((encCNF φ).length + Tℓ φ + Tv (φ, u) : ℕ) : ℝ) ≤
          (c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) + c_u := by
        push_cast; exact htR.trans hmono
      exact h1.trans (Nat.le_ceil _)
    exact_mod_cast hR
  have hT_unsat_opt (p : List Bool × List Bool) (φ : CNF ℕ) (hφ : φ ∈ (optCnfs p).getD [])
      (u : List Bool) (hu : u.length = ℓ_u φ) :
      (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤ T_unsat p.1 := by
    cases hc : optCnfs p with
    | none => rw [hc] at hφ; exact nomatch hφ
    | some cs =>
      rw [hc, Option.getD_some] at hφ
      dsimp only [optCnfs, optCnfsOfHeader] at hc
      split_ifs at hc with hle
      exact hT_unsat_hdr p.1 (undelimit p.2) cs hle hc φ hφ u hu
  have hℓ_bd_hdr (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ witnessHeaderCap spec c_W C_cut D_cut x)
      (hsome : headerToCNFs K_dep K_chk C_cut D_cut c_W spec x hdr = some cnfs)
      (φ : CNF ℕ) (hφ : φ ∈ cnfs) :
      ℓ_u φ ≤ c_ℓ_len * (T_unsat x + 1) := by
    have h1 : Tℓ φ ≤ T_unsat x := by
      have :=
        hT_unsat_hdr x hdr cnfs hle hsome φ hφ (List.replicate (ℓ_u φ) false) List.length_replicate
      omega
    have h2 : ℓ_u φ ≤ c_ℓ_len * (Tℓ φ + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using hℓ_len φ
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 1))
  let R_fold (p : List Bool × List Bool) : ℕ :=
    K_st * (p.2.length + E_max p.1.length + (c_ℓ_len + 2) * (T_unsat p.1 + 1) + 1)
  have hfold_step_le (p : List Bool × List Bool) (i : ℕ) (hi : i < ((optCnfs p).getD []).length) :
      let st :=
        (((optCnfs p).getD []).take i).foldl (verifyStreamStep ℓ_u V_u) (true, dropDelimited p.2)
      let φ := ((optCnfs p).getD [])[i]'hi
      K_st * (st.2.length + (encCNF φ).length + Tℓ φ + ℓ_u φ +
        (if (undelimit st.2).length = ℓ_u φ then Tv (φ, undelimit st.2) else 0) + 1) ≤
        R_fold p := by
    intro st φ
    have hφ : φ ∈ (optCnfs p).getD [] := List.getElem_mem hi
    have hst_len : st.2.length ≤ p.2.length :=
      (foldl_verifyStreamStep_length_le ℓ_u V_u _ _).trans (length_dropDelimited_le p.2)
    have hφ_len : (encCNF φ).length ≤ E_max p.1.length :=
      (length_le_encList_of_mem encCNF hφ).trans (hcnfs_enc_bd p)
    have hTℓ_le : Tℓ φ ≤ T_unsat p.1 := by
      have := hT_unsat_opt p φ hφ (List.replicate (ℓ_u φ) false) List.length_replicate; omega
    have hℓ_le : ℓ_u φ ≤ c_ℓ_len * (T_unsat p.1 + 1) := by
      have h2 : ℓ_u φ ≤ c_ℓ_len * (Tℓ φ + 1) := by
        simpa only [encUnary_apply, List.length_replicate] using hℓ_len φ
      exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hTℓ_le 1))
    have hTv_if : (if (undelimit st.2).length = ℓ_u φ then Tv (φ, undelimit st.2) else 0) ≤
      T_unsat p.1 := by
      split_ifs with heq
      · have := hT_unsat_opt p φ hφ (undelimit st.2) heq; omega
      · exact Nat.zero_le _
    dsimp only [R_fold]
    exact Nat.mul_le_mul_left K_st (by nlinarith)
  have hfoldO := ComputableInO.foldl (encA := encCNF) (encL := encList encCNF) (encB := encSt)
    (list := fun p : List Bool × List Bool => (optCnfs p).getD [])
    (init := fun p => (true, dropDelimited p.2))
    (step := verifyStreamStep ℓ_u V_u)
    hcnfsO ((ComputableInO.const (encMid := encBool) true).prod hustrXW) hstepO
    (R := R_fold) (Q := R_fold) (B := fun p => p.2.length + 3)
    hfold_step_le hfold_step_le
    (fun p i _ => by
      have hst_len : ((((optCnfs p).getD []).take i).foldl (verifyStreamStep ℓ_u V_u)
          (true, dropDelimited p.2)).2.length ≤ p.2.length :=
        (foldl_verifyStreamStep_length_le ℓ_u V_u _ _).trans (length_dropDelimited_le p.2)
      dsimp only [encSt]
      rw [length_encProd]
      simp only [encBool_apply, List.length_singleton, encBits_apply]
      omega)
  have hV_mainO :=
    (hisSomeO.ite hfoldO.fst' (ComputableInO.const (encMid := encBool) false)).of_enc_eq
    (g := verifyHeaderAndStream K_dep K_chk C_cut D_cut c_W spec ℓ_u V_u)
    fun p => congrArg encBool (by simp only [verifyHeaderAndStream, optCnfs, Function.comp_apply])
  let P_ver (n : ℕ) : ℕ :=
    20 * (2 * n + 1) + 2 * (Ccap_t * (n + 1) ^ dcap_t + Ccap_v * (n + 1) ^ dcap_v) +
      2 * (K_le * (Ccap_v * (n + 1) ^ dcap_v + 1)) +
      2 * (Ch_t * (H_poly n + 1) ^ dh_t) + E_max n + Coe_t * (E_max n + 1) ^ doe_t + 10
  have hP_ver_poly : PolynomiallyBounded P_ver := by dsimp only [P_ver]; fun_prop
  have hP_ver_mono {a b : ℕ} (hab : a ≤ b) : P_ver a ≤ P_ver b := by
    dsimp only [P_ver]
    have h1 := Nat.mul_le_mul_left Ccap_t (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dcap_t)
    have h2 := Nat.mul_le_mul_left Ccap_v (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dcap_v)
    have h2k := Nat.mul_le_mul_left K_le (Nat.add_le_add_right h2 1)
    have h3 :=
      Nat.mul_le_mul_left Ch_t (Nat.pow_le_pow_left (Nat.add_le_add_right (hH_mono hab) 1) dh_t)
    have h4 :=
      Nat.mul_le_mul_left Coe_t (Nat.pow_le_pow_left (Nat.add_le_add_right (hE_mono hab) 1) doe_t)
    have h5 := hE_mono hab
    omega
  let C_ver : ℕ := 2 * K_le + K_st * (c_ℓ_len + 2) + 25
  refine ⟨Ccap_v, dcap_v, c_ℓ_len, C_ver, E_max, P_ver, _, _,
    hE_poly, hE_mono, hP_ver_poly, hP_ver_mono, hcap_le_x, hhdr_cnfs_enc, hℓ_bd_hdr, hV_mainO, ?_⟩
  intro p
  let n := p.1.length
  have hxw : (encXW p).length = 2 * n + 1 + p.2.length := by
    dsimp only [encXW, n]; rw [length_encProd]; simp only [encBits_apply]
  have hunf_le : (undelimit p.2).length ≤ p.2.length := length_undelimit_le p.2
  have hTcap_bd : Tcap p.1 ≤ Ccap_t * (n + 1) ^ dcap_t := by
    simpa only [encBits_apply] using hTcap_le p.1
  have hcap_bd : witnessHeaderCap spec c_W C_cut D_cut p.1 ≤ Ccap_v * (n + 1) ^ dcap_v :=
    hcap_le_x p.1
  have hTle_bd : Tle ((undelimit p.2).length, witnessHeaderCap spec c_W C_cut D_cut p.1) ≤
      K_le * p.2.length + K_le * (Ccap_v * (n + 1) ^ dcap_v + 1) := by
    have h1 := (hTle_lin (undelimit p.2).length (witnessHeaderCap spec c_W C_cut D_cut p.1)).trans
      (Nat.mul_le_mul_left K_le (by omega : (undelimit p.2).length +
        witnessHeaderCap spec c_W C_cut D_cut p.1 + 1 ≤
        p.2.length + (Ccap_v * (n + 1) ^ dcap_v + 1)))
    rw [Nat.mul_add] at h1
    exact h1
  have hTh_if : (if decide ((undelimit p.2).length ≤ witnessHeaderCap spec c_W C_cut D_cut p.1) =
    true then
        (encXW p).length + (encXW p).length + Th (p.1, undelimit p.2)
      else (encXW p).length) ≤
      2 * (encXW p).length + Ch_t * (H_poly n + 1) ^ dh_t := by
    split_ifs with hle
    · have h1 := hTh_le (p.1, undelimit p.2)
      have h2 := hhdr_enc_le p.1 (undelimit p.2) (of_decide_eq_true hle)
      have h3 : Th (p.1, undelimit p.2) ≤ Ch_t * (H_poly n + 1) ^ dh_t :=
        h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) dh_t))
      omega
    · omega
  have hopt_enc : (encOption (encList encCNF) (optCnfs p)).length ≤ E_max n := hopt_enc_bd p
  have hToe_bd : Toe (optCnfs p) ≤ Coe_t * (E_max n + 1) ^ doe_t :=
    (hToe_le (optCnfs p)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hopt_enc 1) doe_t))
  have hcnfs_enc : (encList encCNF ((optCnfs p).getD [])).length ≤ E_max n := hcnfs_enc_bd p
  have hcnfs_len : ((optCnfs p).getD []).length ≤ E_max n :=
    (SizedListEncoding.length_le (encA := encCNF) (encL := encList encCNF) _).trans hcnfs_enc
  have hR_le : R_fold p + (p.2.length + 3) + (encList encCNF ((optCnfs p).getD [])).length ≤
      (K_st * (c_ℓ_len + 2) + 4) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    have hinner : p.2.length + E_max n + (c_ℓ_len + 2) * (T_unsat p.1 + 1) + 1 ≤
        (c_ℓ_len + 2) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
      have hmul : (c_ℓ_len + 2) * (p.2.length + E_max n + T_unsat p.1 + 1) =
          (c_ℓ_len + 2) * p.2.length + (c_ℓ_len + 2) * E_max n + (c_ℓ_len + 2) *
            (T_unsat p.1 + 1) := by
        ring
      have hA : p.2.length ≤ (c_ℓ_len + 2) * p.2.length := Nat.le_mul_of_pos_left _ (by omega)
      have hB : E_max n + 1 ≤ (c_ℓ_len + 2) * E_max n + 1 := by
        have := Nat.le_mul_of_pos_left (E_max n) (by omega : 0 < c_ℓ_len + 2); omega
      have hE1 : 1 ≤ E_max n := by dsimp only [E_max]; omega
      have hB2 : E_max n + 1 ≤ (c_ℓ_len + 2) * E_max n := by nlinarith only [hE1]
      omega
    have hK := Nat.mul_le_mul_left K_st hinner
    rw [← Nat.mul_assoc] at hK
    have hrest_le : (p.2.length + 3) + (encList encCNF ((optCnfs p).getD [])).length ≤
        4 * (p.2.length + E_max n + T_unsat p.1 + 1) := by omega
    have hadd := Nat.add_le_add hK hrest_le
    rw [← Nat.add_mul] at hadd
    dsimp only [R_fold]
    rw [add_assoc]
    exact hadd
  have hfold_mul : (((optCnfs p).getD []).length + 1) *
      (R_fold p + (p.2.length + 3) + (encList encCNF ((optCnfs p).getD [])).length) ≤
      (K_st * (c_ℓ_len + 2) + 4) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    have h1 := Nat.mul_le_mul (Nat.add_le_add_right hcnfs_len 1) hR_le
    have heq : (E_max n + 1) *
      ((K_st * (c_ℓ_len + 2) + 4) * (p.2.length + E_max n + T_unsat p.1 + 1)) =
        (K_st * (c_ℓ_len + 2) + 4) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
          ring
    exact h1.trans_eq heq
  have hpart_w : (2 * K_le + 16) * p.2.length ≤
      (2 * K_le + 16) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    have h1 : p.2.length ≤ (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
      have : p.2.length ≤ p.2.length + E_max n + T_unsat p.1 + 1 := by omega
      exact this.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact (Nat.mul_le_mul_left (2 * K_le + 16) h1).trans_eq (by ring)
  have hC_expand : C_ver * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) =
      (2 * K_le + 16) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) +
      (K_st * (c_ℓ_len + 2) + 4) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) +
      5 * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    dsimp only [C_ver]; ring
  have h2K_p2 : 2 * (K_le * p.2.length) + 16 * p.2.length = (2 * K_le + 16) * p.2.length := by ring
  dsimp only [Function.comp_apply]
  have hif_drop : ∀ (b : Bool) (a₁ a₂ : ℕ), (if b = true then a₁ else a₂) ≤ a₁ + a₂ :=
    fun b a₁ a₂ => by
    cases b <;> simp
  have hdrop_top := hif_drop (optCnfs p).isSome
    ((((encXW p).length + (undelimit p.2).length +
        ((encXW p).length + Tcap p.1 + witnessHeaderCap spec c_W C_cut D_cut p.1) +
        Tle ((undelimit p.2).length, witnessHeaderCap spec c_W C_cut D_cut p.1)) +
      (if decide ((undelimit p.2).length ≤ witnessHeaderCap spec c_W C_cut D_cut p.1) = true then
        (encXW p).length + (encXW p).length + Th (p.1, undelimit p.2)
      else (encXW p).length) +
      Toe (optCnfs p)) +
      ((encXW p).length + (encXW p).length) +
      (((optCnfs p).getD []).length + 1) *
        (R_fold p + (p.2.length + 3) + (encList encCNF ((optCnfs p).getD [])).length))
    (encXW p).length
  have h1 : (encProd encBits encBits p).length = (encXW p).length := rfl
  change _ ≤ P_ver n + C_ver * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1)
  simp only [h1]
  dsimp only [P_ver]
  omega

attribute [local irreducible] ComputableInO in
/-- **Unified `NTIME` simulation step** from cut-bounded witness circuits and
`CoNondetDecidableInExpTime (KSAT (K_chk + 1))`: places `H` inside `NTIME (2 ^ (n - n / (2 * M)))`
without polynomial blowup in the exponential witness length. -/
private theorem mem_NTIME_of_cutBounded_witness
    {H : Set (List Bool)} (spec : PackedSpec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (K_dep K_chk C_cut D_cut c_W M : ℕ)
    (hK1 : 1 ≤ K_dep) (hK : K_dep ≤ K_chk) (hM : 4 ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hKSAT : CoNondetDecidableInExpTime (KSAT (K_chk + 1)) encCNF CNF.numVars δ)
    (hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      δ * (((spec.layout x).τ + 3 * witnessCutBudget spec c_W C_cut D_cut x : ℕ) : ℝ) ≤
        (1 - 2 / (M : ℝ)) * (x.length : ℝ) + C₀)
    (hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool)
            (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
          (Cut : Finset (Fin W.size)),
        W.size ≤ witnessSizeBudget spec c_W x ∧
        Cut.card ≤ witnessCutBudget spec c_W C_cut D_cut x ∧
        (∀ w : Wire (packedWidthR (spec.layout x) spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ K_dep) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk) ∧
        (packedFormula (spec.layout x) spec.D (x[·]?)).eval
        (fun v => W.eval (fullInterpretation (k := 2))
          (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true) :
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  classical
  obtain ⟨e_u, ℓ_u, V_u, Tℓ, Sℓ, Tv, Sv, c_u, hℓ_u, hV_u, ht_u, hspec_u⟩ := hKSAT
  obtain ⟨C₀, hrate_x⟩ := hrate
  obtain ⟨Ccap_v, dcap_v, c_ℓ_len, C_ver, E_max, P_ver, T_ver, S_ver,
    hE_poly, hE_mono, hP_ver_poly, hP_ver_mono, hcap_val, hhdr_cnfs_enc, hℓ_bd_hdr,
    hV_mainO, hT_ver_le⟩ :=
    computableInO_verifyHeaderAndStream spec K_dep K_chk C_cut D_cut c_W hK1 hK hδ hℓ_u hV_u
      ht_u
  let V_max (x : List Bool) : ℕ := (spec.layout x).τ + 3 * witnessCutBudget spec c_W C_cut D_cut x
  let T_unsat (x : List Bool) : ℕ :=
    ⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊
  -- Compute witness length `2 ^ (|x| - |x| / M)` in unary via `ComputableInO.unary_two_pow`
  have hlen_pt : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    (ComputableInPolyTime.encoding_length encBits).of_enc_eq fun _ => rfl
  have hexp_pt : ComputableInPolyTime (fun x : List Bool => x.length - x.length / M)
      encBits encUnary :=
    ComputableInPolyTime.unary_sub' hlen_pt
      ((ComputableInPolyTime.unary_div_const M).comp hlen_pt)
  obtain ⟨Texp, Sexp, hTexp, _, hexpO⟩ := hexp_pt.exists_computableInO
  obtain ⟨Cexp_t, dexp_t, hTexp_le⟩ := hTexp.exists_le
  have hℓ_bigO := ComputableInO.unary_two_pow.comp hexpO
  -- Bound `T_unsat x ≤ P_unsat |x| * 2 ^ ((1 - 2 / M) * |x|)`
  let C_u2 : ℕ := c_u * 2 ^ C₀ + c_u + 1
  let P_unsat (n : ℕ) : ℕ := C_u2 * (E_max n + 1) ^ e_u + 1
  have hP_unsat_poly : PolynomiallyBounded P_unsat := by dsimp only [P_unsat]; fun_prop
  have hP_unsat_mono {a b : ℕ} (hab : a ≤ b) : P_unsat a ≤ P_unsat b := by
    dsimp only [P_unsat]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right (hE_mono hab) 1) e_u
    nlinarith
  have hT_unsat_rpow (x : List Bool) :
      ((T_unsat x : ℕ) : ℝ) ≤
        (P_unsat x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
    have hpow_le : (2 : ℝ) ^ (δ * (V_max x : ℝ)) ≤
        (2 : ℝ) ^ (C₀ : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hrate_x x)
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
      refine Real.one_le_rpow (by norm_num) (mul_nonneg ?_ (Nat.cast_nonneg _))
      have hM_ge : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hdiv : (2 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hE_ge1 : (1 : ℝ) ≤ ((E_max x.length : ℝ) + 1) ^ e_u :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hceil_le : ((T_unsat x : ℕ) : ℝ) ≤
        ((c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) + c_u) +
          1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2C0 : (2 : ℝ) ^ (C₀ : ℝ) = (2 : ℝ) ^ C₀ := Real.rpow_natCast 2 C₀
    have hstep1 : (c_u : ℝ) * ((2 : ℝ) ^ (δ * (V_max x : ℝ)) * ((E_max x.length : ℝ) + 1) ^ e_u) ≤
        (c_u : ℝ) * (2 : ℝ) ^ C₀ * ((E_max x.length : ℝ) + 1) ^ e_u *
          (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
      rw [← h2C0]
      have :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity : 0 ≤ ((E_max x.length : ℝ) + 1) ^ e_u)
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg c_u)
      linarith
    have hstep2 : (c_u : ℝ) + 1 ≤ ((c_u : ℝ) + 1) * ((E_max x.length : ℝ) + 1) ^ e_u *
        (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
      have hprod : (1 : ℝ) ≤ ((E_max x.length : ℝ) + 1) ^ e_u *
          (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by nlinarith
      nlinarith
    dsimp only [P_unsat, C_u2]
    push_cast
    nlinarith
  -- Polynomial coefficients `P_wit` (for witness length) and `P_run` (for total runtime)
  let P_wit (n : ℕ) : ℕ :=
    2 * (Ccap_v * (n + 1) ^ dcap_v) + 1 + E_max n * (2 * c_ℓ_len * (P_unsat n + 1) + 1) + P_unsat n
  let P_run (n : ℕ) : ℕ :=
    4 * n + 4 + Cexp_t * (n + 1) ^ dexp_t + P_ver n + C_ver * (E_max n + 1) * (E_max n + 3) + 4
  have hP_wit_poly : PolynomiallyBounded P_wit := by dsimp only [P_wit]; fun_prop
  have hP_run_poly : PolynomiallyBounded P_run := by dsimp only [P_run]; fun_prop
  have hP_wit_mono {a b : ℕ} (hab : a ≤ b) : P_wit a ≤ P_wit b := by
    dsimp only [P_wit]
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dcap_v
    have h2 := hE_mono hab
    have h3 := hP_unsat_mono hab
    have h4 := Nat.mul_le_mul h2 (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * c_ℓ_len)
      (Nat.add_le_add_right h3 1)) 1)
    nlinarith
  have hP_run_mono {a b : ℕ} (hab : a ≤ b) : P_run a ≤ P_run b := by
    dsimp only [P_run]
    have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) dexp_t
    have h2 := hP_ver_mono hab
    have h3 := hE_mono hab
    have h4 := Nat.mul_le_mul (Nat.add_le_add_right h3 1) (Nat.add_le_add_right h3 3)
    nlinarith
  let Q_comb (q : ℕ) : ℕ := P_wit (2 * M * (q + 1)) + P_run (2 * M * (q + 1)) + 1
  have hQ_comb_poly : PolynomiallyBounded Q_comb := by
    have hlin : PolynomiallyBounded (fun q => 2 * M * (q + 1)) := by fun_prop
    have h1 := hP_wit_poly.comp hlin
    have h2 := hP_run_poly.comp hlin
    dsimp only [Q_comb]; fun_prop
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hQ_comb_poly.eventually_lt_two_pow
  let M₀ : ℕ := 2 * M * Q₀
  -- Finite lookup table for `|x| < M₀`
  let smallList : List (List Bool) := (allBitStringsLe M₀).filter fun y => decide (y ∈ H)
  let isSmall (x : List Bool) : Bool := smallList.any fun y => decide (x = y)
  have hisSmall_iff (x : List Bool) (hx : x.length < M₀) : isSmall x = true ↔ x ∈ H := by
    simp only [isSmall, smallList, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨y, ⟨_, hyH⟩, rfl⟩; exact hyH
    · intro hxH; exact ⟨x, ⟨mem_allBitStringsLe_of_length_le hx.le, hxH⟩, rfl⟩
  obtain ⟨Tsm, Ssm, hTsm, _, hisSmallO⟩ :=
    (computableInPolyTime_any_eq smallList).exists_computableInO
  have hltM0_pt : ComputableInPolyTime (fun x : List Bool => decide (x.length < M₀))
      encBits encBool :=
    ComputableInPolyTime.unary_lt' hlen_pt (ComputableInPolyTime.const M₀)
  obtain ⟨Tlt, Slt, hTlt, _, hltM0O⟩ := hltM0_pt.exists_computableInO
  let encXW := encProd encBits encBits
  have hxXW := ComputableInO.fst encBits encBits
  let ℓ_tot (x : List Bool) : ℕ := if x.length < M₀ then 0 else 2 ^ (x.length - x.length / M)
  let V_tot (p : List Bool × List Bool) : Bool :=
    if p.1.length < M₀ then isSmall p.1
    else verifyHeaderAndStream K_dep K_chk C_cut D_cut c_W spec ℓ_u V_u p
  have hℓ_totO := (hltM0O.ite (ComputableInO.const (encMid := encUnary) 0) hℓ_bigO).of_enc_eq
    (g := ℓ_tot) fun x =>
      congrArg encUnary (by simp only [ℓ_tot, decide_eq_true_eq, Function.comp_apply])
  have hV_totO := ((hltM0O.comp hxXW).ite (hisSmallO.comp hxXW) hV_mainO).of_enc_eq
    (g := V_tot) fun p =>
      congrArg encBool (by simp only [V_tot, isSmall, decide_eq_true_eq, Function.comp_apply])
  -- Exponent-gap bounds for `M₀ ≤ n`
  have hwit_le_two_pow (x : List Bool) (hn : M₀ ≤ x.length) :
      (P_wit x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) ≤
        ((2 ^ (x.length - x.length / M) : ℕ) : ℝ) := by
    let n := x.length
    have hq_ge : Q₀ ≤ n / (2 * M) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
    have hn_le : n ≤ 2 * M * (n / (2 * M) + 1) := (Nat.lt_mul_div_succ n (by omega : 0 < 2 * M)).le
    have hPwit_lt : P_wit n ≤ 2 ^ (n / M) := by
      have h1 : P_wit (2 * M * (n / (2 * M) + 1)) < 2 ^ (n / (2 * M)) :=
        lt_of_le_of_lt (by dsimp only [Q_comb]; omega) (hQ₀ _ hq_ge)
      have hdiv_le : n / (2 * M) ≤ n / M := Nat.div_le_div_left (by omega) (by omega)
      exact ((hP_wit_mono hn_le).trans h1.le).trans (Nat.pow_le_pow_right Nat.one_lt_two.le hdiv_le)
    have hexp_le : (1 - 2 / (M : ℝ)) * (n : ℝ) + ((n / M : ℕ) : ℝ) ≤ ((n - n / M : ℕ) : ℝ) := by
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hdivR : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hMpos]
        exact_mod_cast (mul_comm (n / M) M ▸ Nat.mul_div_le n M)
      rw [Nat.cast_sub (Nat.div_le_self n M)]
      have h2div : (1 - 2 / (M : ℝ)) * (n : ℝ) = (n : ℝ) - 2 * ((n : ℝ) / (M : ℝ)) := by ring
      linarith
    calc (P_wit n : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ))
        ≤ ((2 ^ (n / M) : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hPwit_lt) (by positivity)
      _ = (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ) + ((n / M : ℕ) : ℝ)) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm, Real.rpow_natCast]; norm_cast
      _ ≤ (2 : ℝ) ^ ((n - n / M : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = ((2 ^ (n - n / M) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
  have hT_unsat_le_two_pow (x : List Bool) (hn : M₀ ≤ x.length) :
      T_unsat x ≤ 2 ^ (x.length - x.length / M) := by
    have h2 : (P_unsat x.length : ℝ) ≤ (P_wit x.length : ℝ) := by
      exact_mod_cast (by dsimp only [P_wit]; omega : P_unsat x.length ≤ P_wit x.length)
    exact_mod_cast (hT_unsat_rpow x).trans
      ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (hwit_le_two_pow x hn))
  -- Total runtime bound for `setOf_exists_mem_NTIME`
  obtain ⟨Clt, dlt, hTlt_le⟩ := hTlt.exists_le
  obtain ⟨Csm, dsm, hTsm_le⟩ := hTsm.exists_le
  let P_lt (n : ℕ) : ℕ := 2 * Clt * (n + 1) ^ dlt + 1
  have hPlt_poly : PolynomiallyBounded P_lt := by dsimp only [P_lt]; fun_prop
  obtain ⟨C_lt2, hC_lt2⟩ :=
    (hPlt_poly.comp (show PolynomiallyBounded (fun q => 2 * q +
      1) by fun_prop)).exists_le_mul_two_pow
  let C_small : ℕ := M₀ + 3 * (Clt * (M₀ + 1) ^ dlt) + Csm * (M₀ + 1) ^ dsm + 10 * M₀ + 10
  have hrun_bound : ∀ x w, w.length = ℓ_tot x →
      (encBits x).length +
        (Tlt x + if decide (x.length < M₀) = true then (encBits x).length
          else Texp x + (x.length - x.length / M + 1) * 2 ^ (x.length - x.length / M)) +
        ((encXW (x, w)).length + Tlt x +
          if decide (x.length < M₀) = true then (encXW (x, w)).length + Tsm x else T_ver (x, w)) ≤
      (C_small + C_lt2 + 4) * 2 ^ (x.length - x.length / (2 * M)) + (C_small + C_lt2 + 4) := by
    intro x w hw
    simp only [encBits_apply]
    by_cases hlt : x.length < M₀
    · have hwnil : w = [] := List.length_eq_zero_iff.mp (by simpa [ℓ_tot, hlt] using hw)
      have hxw : (encXW (x, w)).length = 2 * x.length + 1 := by simp [encXW, hwnil]
      have hTlt_x : Tlt x ≤ Clt * (M₀ + 1) ^ dlt :=
        (hTlt_le x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) dlt))
      have hTsm_x : Tsm x ≤ Csm * (M₀ + 1) ^ dsm :=
        (hTsm_le x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) dsm))
      simp only [hlt, decide_true, ↓reduceIte, hxw]
      dsimp only [C_small]
      omega
    · have hn : M₀ ≤ x.length := Nat.le_of_not_lt hlt
      let n := x.length
      have hw_eq : w.length = 2 ^ (n - n / M) := by simpa only [ℓ_tot, hlt, ↓reduceIte] using hw
      have h2pow_ge1 : 1 ≤ 2 ^ (n - n / M) := Nat.one_le_two_pow
      have hxw : (encXW (x, w)).length = 2 * n + 1 + 2 ^ (n - n / M) := by
        dsimp only [encXW]; rw [length_encProd]; simp only [encBits_apply, hw_eq]; rfl
      have hTexp_bd : Texp x ≤ Cexp_t * (n + 1) ^ dexp_t := by
        simpa only [encBits_apply] using hTexp_le x
      have hTunsat : T_unsat x ≤ 2 ^ (n - n / M) := hT_unsat_le_two_pow x hn
      have hTver_bd : T_ver (x, w) ≤
          (P_ver n + C_ver * (E_max n + 1) * (E_max n + 3)) * 2 ^ (n - n / M) := by
        have h1 : T_ver (x, w) ≤ P_ver n + C_ver * (E_max n + 1) *
            (2 ^ (n - n / M) + E_max n + T_unsat x + 1) := by
          have := hT_ver_le (x, w)
          dsimp only at this
          rw [hw_eq] at this
          exact this
        have hP : P_ver n ≤ P_ver n * 2 ^ (n - n / M) := Nat.le_mul_of_pos_right _ h2pow_ge1
        have hinner : 2 ^ (n - n / M) + E_max n + T_unsat x + 1 ≤
            (E_max n + 3) * 2 ^ (n - n / M) := by
          have hE : E_max n ≤ E_max n * 2 ^ (n - n / M) := Nat.le_mul_of_pos_right _ h2pow_ge1
          linarith only [hTunsat, h2pow_ge1, hE]
        have h2 := Nat.mul_le_mul_left (C_ver * (E_max n + 1)) hinner
        have heq : C_ver * (E_max n + 1) * ((E_max n + 3) * 2 ^ (n - n / M)) =
            C_ver * (E_max n + 1) * (E_max n + 3) * 2 ^ (n - n / M) := by ring
        have hadd : (P_ver n + C_ver * (E_max n + 1) * (E_max n + 3)) * 2 ^ (n - n / M) =
            P_ver n * 2 ^ (n - n / M) + C_ver * (E_max n + 1) * (E_max n + 3) * 2 ^ (n - n / M) :=
              by
          ring
        linarith only [h1, hP, h2, heq, hadd]
      have hPrun_le : P_run n * 2 ^ (n - n / M) ≤ 2 ^ (n - n / (2 * M)) := by
        have hq_ge : Q₀ ≤ n / (2 * M) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
        have hn_le : n ≤ 2 * M * (n / (2 * M) + 1) :=
          (Nat.lt_mul_div_succ n (by omega : 0 < 2 * M)).le
        have hPrun_lt : P_run n ≤ 2 ^ (n / (2 * M)) :=
          (hP_run_mono hn_le).trans
            (lt_of_le_of_lt (by dsimp only [Q_comb]; omega) (hQ₀ _ hq_ge)).le
        have hsum_exp : (n - n / M) + n / (2 * M) ≤ n - n / (2 * M) := by
          have hdiv2 : n / (2 * M) = (n / M) / 2 := by
            rw [Nat.mul_comm 2 M, ← Nat.div_div_eq_div_mul]
          have hle_n : n / M ≤ n := Nat.div_le_self n M
          omega
        calc P_run n * 2 ^ (n - n / M)
            ≤ 2 ^ (n / (2 * M)) * 2 ^ (n - n / M) := Nat.mul_le_mul_right _ hPrun_lt
          _ = 2 ^ ((n - n / M) + n / (2 * M)) := by rw [mul_comm, ← pow_add]
          _ ≤ 2 ^ (n - n / (2 * M)) := Nat.pow_le_pow_right Nat.one_lt_two.le hsum_exp
      have hTlt_bd : 2 * Tlt x ≤ C_lt2 * 2 ^ (n - n / (2 * M)) := by
        have h1 : 2 * Tlt x ≤ P_lt n := by
          have hle : Tlt x ≤ Clt * (n + 1) ^ dlt := by simpa only [encBits_apply] using hTlt_le x
          dsimp only [P_lt]
          linarith only [hle]
        have hPlt_m : P_lt n ≤ P_lt (2 * (n / 2) + 1) := by
          dsimp only [P_lt]
          have hpow := Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * (n / 2) + 1 + 1) dlt
          have := Nat.mul_le_mul_left (2 * Clt) hpow
          linarith only [this]
        have hdiv2 : n / 2 ≤ n - n / (2 * M) := by
          have : n / (2 * M) ≤ n / 2 := Nat.div_le_div_left (by omega) (by omega)
          omega
        exact (h1.trans (hPlt_m.trans (hC_lt2 (n / 2)))).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.one_lt_two.le hdiv2))
      simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hxw]
      have hsub_mul : (n - n / M + 1) * 2 ^ (n - n / M) ≤ (n + 1) * 2 ^ (n - n / M) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le n (n / M)) 1)
      have hbase_le : n + Texp x + (n - n / M + 1) * 2 ^ (n - n / M) +
        (2 * n + 1 + 2 ^ (n - n / M)) +
          T_ver (x, w) ≤ P_run n * 2 ^ (n - n / M) := by
        have hsmall_mul : 3 * n + 1 + Cexp_t * (n + 1) ^ dexp_t ≤
            (3 * n + 1 + Cexp_t * (n + 1) ^ dexp_t) * 2 ^ (n - n / M) :=
          Nat.le_mul_of_pos_right _ h2pow_ge1
        have hexpand : P_run n * 2 ^ (n - n / M) =
            (3 * n + 1 + Cexp_t * (n + 1) ^ dexp_t) * 2 ^ (n - n / M) +
            (n + 1) * 2 ^ (n - n / M) + 2 ^ (n - n / M) +
            (P_ver n + C_ver * (E_max n + 1) * (E_max n + 3)) * 2 ^ (n - n / M) +
            5 * 2 ^ (n - n / M) := by
          dsimp only [P_run]; ring
        omega
      have htot_eq : (C_small + C_lt2 + 4) * 2 ^ (n - n / (2 * M)) =
          C_small * 2 ^ (n - n / (2 * M)) + C_lt2 * 2 ^ (n - n / (2 * M)) +
          4 * 2 ^ (n - n / (2 * M)) := by ring
      change n + (Tlt x + (Texp x + (n - n / M + 1) * 2 ^ (n - n / M))) +
          ((2 * n + 1 + 2 ^ (n - n / M)) + Tlt x + T_ver (x, w)) ≤
          (C_small + C_lt2 + 4) * 2 ^ (n - n / (2 * M)) + (C_small + C_lt2 + 4)
      have hfinal_sum : n + (Tlt x + (Texp x + (n - n / M + 1) * 2 ^ (n - n / M))) +
          ((2 * n + 1 + 2 ^ (n - n / M)) + Tlt x + T_ver (x, w)) ≤
          2 * Tlt x + P_run n * 2 ^ (n - n / M) := by omega
      have hfinal_le : 2 * Tlt x + P_run n * 2 ^ (n - n / M) ≤
          C_lt2 * 2 ^ (n - n / (2 * M)) + 2 ^ (n - n / (2 * M)) :=
        Nat.add_le_add hTlt_bd hPrun_le
      omega
  -- Exact language correctness `{x | ∃ w, w.length = ℓ_tot x ∧ V_tot (x, w) = true} = H`
  have hlang : {x : List Bool | ∃ w : List Bool, w.length = ℓ_tot x ∧ V_tot (x, w) = true} = H := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hlt : x.length < M₀
    · simp only [ℓ_tot, V_tot, hlt, ↓reduceIte]
      constructor
      · rintro ⟨w, -, hsm⟩; exact (hisSmall_iff x hlt).mp hsm
      · intro hxH; exact ⟨[], rfl, (hisSmall_iff x hlt).mpr hxH⟩
    · have hn : M₀ ≤ x.length := Nat.le_of_not_lt hlt
      simp only [ℓ_tot, V_tot, hlt, ↓reduceIte]
      constructor
      · rintro ⟨w, -, hVm⟩
        dsimp only [verifyHeaderAndStream] at hVm
        split_ifs at hVm with hsome
        obtain ⟨cnfs, hcnfs⟩ := Option.isSome_iff_exists.mp hsome
        have hhdr_some :
            headerToCNFs K_dep K_chk C_cut D_cut c_W spec x (undelimit w) = some cnfs := by
          dsimp only [optCnfsOfHeader] at hcnfs
          split_ifs at hcnfs
          exact hcnfs
        rw [hcnfs, Option.getD_some] at hVm
        have ⟨_, hcerts⟩ := foldl_verifyStreamStep_sound ℓ_u V_u cnfs (true, dropDelimited w) hVm
        have hunsat : ∀ φ ∈ cnfs, φ ∉ KSAT (K_chk + 1) := fun φ hφ => (hspec_u φ).mpr (hcerts φ hφ)
        exact (hH_iff x).mpr
          (((headerToCNFs_spec K_dep K_chk C_cut D_cut c_W hK1 hK spec x).1
            (undelimit w) cnfs hhdr_some).2 hunsat)
      · intro hxH
        obtain ⟨W, Cut, hW_sz, hCut_card, hres_bd, hchk_bd, hsat⟩ := hwit x hxH
        obtain ⟨hdr, cnfs, hhdr_le, hhdr_some, hunsat⟩ :=
          (headerToCNFs_spec K_dep K_chk C_cut D_cut c_W hK1 hK spec x).2
            W Cut hW_sz hCut_card hres_bd hchk_bd hsat
        have hex_cert : ∀ φ ∈ cnfs, ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true :=
          fun φ hφ => (hspec_u φ).mp (hunsat φ hφ)
        let certs (φ : CNF ℕ) : List Bool :=
          if h : φ ∈ cnfs then Classical.choose (hex_cert φ h) else []
        have hcerts_spec (φ : CNF ℕ) (hφ : φ ∈ cnfs) :
            (certs φ).length = ℓ_u φ ∧ V_u (φ, certs φ) = true := by
          simp only [certs, hφ, ↓reduceDIte]
          exact Classical.choose_spec (hex_cert φ hφ)
        let stream := cnfs.flatMap fun φ => delimit (certs φ)
        let w_core := delimit hdr ++ stream
        have hcnfs_len' : cnfs.length ≤ E_max x.length :=
          (SizedListEncoding.length_le (encA := encCNF) (encL := encList encCNF) cnfs).trans
            (hhdr_cnfs_enc x hdr cnfs hhdr_le hhdr_some)
        have hcert_len_bd (φ : CNF ℕ) (hφ : φ ∈ cnfs) :
            (delimit (certs φ)).length ≤ 2 * c_ℓ_len * (T_unsat x + 1) + 1 := by
          rw [length_delimit, (hcerts_spec φ hφ).1]
          have hℓ : ℓ_u φ ≤ c_ℓ_len * (T_unsat x + 1) := hℓ_bd_hdr x hdr cnfs hhdr_le hhdr_some φ hφ
          have h2ℓ := Nat.mul_le_mul_left 2 hℓ
          rw [← Nat.mul_assoc] at h2ℓ
          omega
        have hstream_le : stream.length ≤ E_max x.length * (2 * c_ℓ_len * (T_unsat x + 1) + 1) :=
          (List.length_flatMap_le hcert_len_bd).trans
            (Nat.mul_le_mul_right _ hcnfs_len')
        have hwcore_le : w_core.length ≤ 2 ^ (x.length - x.length / M) := by
          have hcap_le := hcap_val x
          have hlen_core : w_core.length ≤
              2 * (Ccap_v * (x.length + 1) ^ dcap_v) + 1 +
              E_max x.length * (2 * c_ℓ_len * (T_unsat x + 1) + 1) := by
            dsimp only [w_core]; rw [List.length_append, length_delimit]; omega
          have hT_r := hT_unsat_rpow x
          have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
            refine Real.one_le_rpow (by norm_num) (mul_nonneg ?_ (Nat.cast_nonneg _))
            have hM_ge : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            have hdiv : (2 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            linarith
          have hwcore_r : ((w_core.length : ℕ) : ℝ) ≤
              (P_wit x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
            have hcast : ((w_core.length : ℕ) : ℝ) ≤
                2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1 +
                (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((T_unsat x : ℝ) + 1) + 1) := by
              exact_mod_cast hlen_core
            have hT_add1 : (T_unsat x : ℝ) + 1 ≤
                ((P_unsat x.length : ℝ) + 1) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
              have hP0 : (0 : ℝ) ≤ (P_unsat x.length : ℝ) := Nat.cast_nonneg _
              linarith only [hT_r, h2pow_ge1, hP0]
            have hE_part : (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((T_unsat x : ℝ) + 1) + 1) ≤
                (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((P_unsat x.length : ℝ) + 1) + 1) *
                  (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
              have h1 : 2 * (c_ℓ_len : ℝ) * ((T_unsat x : ℝ) + 1) + 1 ≤
                  (2 * (c_ℓ_len : ℝ) * ((P_unsat x.length : ℝ) + 1) + 1) *
                    (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
                have h2c :=
                  mul_le_mul_of_nonneg_left hT_add1 (by positivity : (0 : ℝ) ≤ 2 * (c_ℓ_len : ℝ))
                linarith only [h2c, h2pow_ge1]
              have hE1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (E_max x.length))
              linarith only [hE1]
            have hcap_nn : (0 : ℝ) ≤ 2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1 := by
              positivity
            have hcap_mul : 2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1 ≤
                (2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1) *
                  (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) :=
              le_mul_of_one_le_right hcap_nn h2pow_ge1
            have hPwit_eq : (P_wit x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) =
                (2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1) *
                  (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) +
                (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((P_unsat x.length : ℝ) + 1) + 1) *
                  (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) +
                (P_unsat x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by
              dsimp only [P_wit]; push_cast; ring
            have hPu_nn : (0 : ℝ) ≤ (P_unsat x.length : ℝ) *
                (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) := by positivity
            linarith only [hcast, hE_part, hcap_mul, hPwit_eq, hPu_nn]
          exact_mod_cast hwcore_r.trans (hwit_le_two_pow x hn)
        let pad : List Bool := List.replicate (2 ^ (x.length - x.length / M) - w_core.length) false
        let w : List Bool := w_core ++ pad
        refine ⟨w, ?_, ?_⟩
        · dsimp only [w, pad]; rw [List.length_append, List.length_replicate]; omega
        · have hw_eq' : w = delimit hdr ++ (stream ++ pad) := by
            dsimp only [w, w_core]; rw [List.append_assoc]
          have hunf_w : undelimit w = hdr := by rw [hw_eq', undelimit_delimit_append]
          have hdrop_w : dropDelimited w = stream ++ pad := by
            rw [hw_eq', dropDelimited_delimit_append]
          have hopt_w : optCnfsOfHeader K_dep K_chk C_cut D_cut c_W spec (x, w) = some cnfs := by
            dsimp only [optCnfsOfHeader]; rw [hunf_w]; simp only [hhdr_le, ↓reduceIte, hhdr_some]
          dsimp only [verifyHeaderAndStream]
          simp only [hopt_w, Option.isSome_some, ↓reduceIte, Option.getD_some, hdrop_w]
          exact foldl_verifyStreamStep_complete ℓ_u V_u cnfs certs hcerts_spec pad
  rw [← hlang]
  exact setOf_exists_mem_NTIME hℓ_totO hV_totO (C := C_small + C_lt2 + 4) hrun_bound

/-! #### Auxiliary asymptotic helpers for CGIMPS16 Theorem 1(1) and `¬NSETH` treewidth bounds -/

/-- For every `A ≥ 1`, `Nat.log 2 (n + 2) ≤ n / A + k₀` for a constant `k₀`. -/
private theorem exists_natLog_le_div_add (A : ℕ) (hA : 1 ≤ A) :
    ∃ k₀ : ℕ, ∀ n : ℕ, Nat.log 2 (n + 2) ≤ n / A + k₀ := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun k => A * k + 2) (by fun_prop))
  refine ⟨k₀, fun n => ?_⟩
  by_cases h : k₀ ≤ Nat.log 2 (n + 2)
  · have hlt := hk₀ (Nat.log 2 (n + 2)) h
    have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    have hmul : Nat.log 2 (n + 2) * A ≤ n := by nlinarith
    exact ((Nat.le_div_iff_mul_le hA).mpr hmul).trans (Nat.le_add_right _ _)
  · exact (Nat.lt_of_not_ge h).le.trans (Nat.le_add_left _ _)

/-- For any `k` and `K ≥ 1`, `2 ^ (n - n / K) ≤ 2 ^ n / (n + 1) ^ k` eventually. -/
private theorem eventually_two_pow_sub_div_le_div_pow (k K : ℕ) (hK : 0 < K) :
    ∀ᶠ n in atTop, 2 ^ (n - n / K) ≤ 2 ^ n / (n + 1) ^ k := by
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun q => (K * (q + 1) + 1) ^ k) (by fun_prop))
  refine eventually_atTop.mpr ⟨K * q₀, fun n hn => ?_⟩
  have hq : q₀ ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; exact hn)
  have hn_lt : n < K * (n / K + 1) := Nat.lt_mul_div_succ n hK
  have hpow_lt : (n + 1) ^ k ≤ 2 ^ (n / K) :=
    (Nat.pow_le_pow_left (by omega) k).trans (hq₀ (n / K) hq).le
  have hmul : 2 ^ (n - n / K) * (n + 1) ^ k ≤ 2 ^ n := by
    calc 2 ^ (n - n / K) * (n + 1) ^ k
        ≤ 2 ^ (n - n / K) * 2 ^ (n / K) := Nat.mul_le_mul_left _ hpow_lt
      _ = 2 ^ ((n - n / K) + n / K) := (pow_add 2 _ _).symm
      _ = 2 ^ n := by rw [Nat.sub_add_cancel (Nat.div_le_self n K)]
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).mpr hmul

/-- Linear upper bound on `witnessSizeBudget spec c_W x` for any `spec` with quasilinear
`packedWidthR`. -/
private theorem exists_witnessSizeBudget_linear (spec : PackedSpec) (c_spec c_W : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) :
    ∃ C_s : ℕ, ∀ x, witnessSizeBudget spec c_W x ≤ 4 * c_W * x.length + C_s := by
  obtain ⟨k₀, hk₀⟩ := exists_natLog_le_div_add (c_spec + 1) (by omega)
  refine ⟨c_W * (c_spec * k₀ + c_spec + 2) + 2, fun x => ?_⟩
  have hlog : c_spec * Nat.log 2 (x.length + 2) ≤ x.length + c_spec * k₀ := by
    have h1 := hk₀ x.length
    have h2 : c_spec * (x.length / (c_spec + 1)) ≤ x.length := by
      have := Nat.mul_div_le x.length (c_spec + 1)
      nlinarith
    nlinarith
  have hr : packedWidthR (spec.layout x) spec.D.pairs.length ≤
      2 * x.length + c_spec * k₀ + c_spec := by
    have := hr_le x; omega
  dsimp only [witnessSizeBudget]
  nlinarith


/-- Any `B₂` circuit `W` agreeing with a circuit `C` for `R_red.witnessLanguage` when `delimit x`
is prepended to `y : BitString (R_red.variableBits x)` outputs a satisfying assignment for
`R_red.formula x` whenever that formula is satisfiable. -/
private theorem eval_formula_of_prefix_witness_circuit {H : Set (List Bool)}
    (R_red : PolySuccinctReduction H) {x : List Bool} (hsat : (R_red.formula x).Satisfiable)
    (C : Circuit (fullSignature 2 Bool) ((delimit x).length + R_red.variableBits x) 1)
    (hcomp : C.Computes (fullInterpretation (k := 2))
      (single (R_red.witnessLanguage.slice ((delimit x).length + R_red.variableBits x))))
    (W : Circuit (fullSignature 2 Bool) (R_red.variableBits x) 1)
    (heval_W : ∀ y : BitString (R_red.variableBits x),
      W.eval (fullInterpretation (k := 2)) y 0 =
        C.eval (fullInterpretation (k := 2))
          (fun k => if hk : k.val < (delimit x).length then (delimit x)[k.val]
            else y ⟨k.val - (delimit x).length, by omega⟩) 0) :
    (R_red.formula x).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (R_red.variableBits x) v) 0) = true := by
  have hsat_mem : R_red.formula x ∈ SAT := mem_SAT.mpr hsat
  have hwit_sat : (R_red.formula x).eval
      (fun v => Cslib.Complexity.SAT.witnessBit (R_red.formula x, v)) = true :=
    Cslib.Complexity.SAT.eval_witnessBit hsat_mem
  have hvars_lt : ∀ cl ∈ R_red.formula x, ∀ lit ∈ cl, lit.1 < 2 ^ R_red.variableBits x := by
    intro cl hcl lit hlit
    simp only [PolySuccinctReduction.formula, List.mem_map, List.mem_range] at hcl
    obtain ⟨i, _, rfl⟩ := hcl
    exact R_red.clause_lt x i lit hlit
  rw [eval_congr_of_vars_lt hvars_lt (g := fun v =>
      Cslib.Complexity.SAT.witnessBit (R_red.formula x, v))]
  · exact hwit_sat
  · intro v hv
    rw [heval_W (natToBitString (R_red.variableBits x) v)]
    have hslice := congr_fun (hcomp fun k =>
      if hk : k.val < (delimit x).length then (delimit x)[k.val]
      else natToBitString (R_red.variableBits x) v ⟨k.val - (delimit x).length, by omega⟩) 0
    dsimp only [single, Language.slice] at hslice
    rw [hslice, ofFn_pref_append]
    have hiff := R_red.delimit_append_mem_witnessLanguage_iff x
      (natToBitString (R_red.variableBits x) v)
    rw [binaryValue_ofFn_natToBitString hv] at hiff
    cases hc : Cslib.Complexity.SAT.witnessBit (R_red.formula x, v)
    · simp only [decide_eq_false_iff_not]
      exact fun hm => by have := hiff.mp hm; simp [hc] at this
    · simp only [decide_eq_true_eq]
      exact hiff.mpr hc

/-- Any `B₂` circuit `W` agreeing with a circuit `C` for `(spec.toReduction hH_iff).witnessLanguage`
when `delimit x` is prepended to `y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length)`
outputs a satisfying assignment for `packedFormula (spec.layout x) spec.D (x[·]?)` whenever that
formula is satisfiable. -/
private theorem eval_packedFormula_of_prefix_witness_circuit {H : Set (List Bool)}
    {spec : PackedSpec}
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    {x : List Bool} (hsat : (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (C : Circuit (fullSignature 2 Bool)
      ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (hcomp : C.Computes (fullInterpretation (k := 2))
      (single ((spec.toReduction hH_iff).witnessLanguage.slice
        ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length))))
    (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (heval_W : ∀ y : BitString (packedWidthR (spec.layout x) spec.D.pairs.length),
      W.eval (fullInterpretation (k := 2)) y 0 =
        C.eval (fullInterpretation (k := 2))
          (fun k => if hk : k.val < (delimit x).length then (delimit x)[k.val]
            else y ⟨k.val - (delimit x).length, by omega⟩) 0) :
    (packedFormula (spec.layout x) spec.D (x[·]?)).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true :=
  eval_formula_of_prefix_witness_circuit (spec.toReduction hH_iff) hsat C hcomp W heval_W

/-- Hardwire `delimit x` into a circuit computing `(spec.toReduction hH_iff).witnessLanguage` at
input length `(delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length` to obtain a
witness circuit `W` satisfying `packedFormula (spec.layout x) spec.D (x[·]?)`. -/
private theorem exists_hardwired_witness_circuit {H : Set (List Bool)} {spec : PackedSpec}
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    {x : List Bool} {c_W : ℕ}
    (hsat : (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (C : Circuit (fullSignature 2 Bool)
      ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (hcomp : C.Computes (fullInterpretation (k := 2))
      (single ((spec.toReduction hH_iff).witnessLanguage.slice
        ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length))))
    (hsz : C.size ≤
      c_W * ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length + 1)) :
    let W := hardwirePrefixB2 (delimit x) C
    W.size ≤ witnessSizeBudget spec c_W x ∧
    (gateGraph W).treewidth ≤ (gateGraph C).treewidth + 2 ∧
    (packedFormula (spec.layout x) spec.D (x[·]?)).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true := by
  intro W
  refine ⟨?_, treewidth_gateGraph_hardwirePrefixB2_le (delimit x) C,
    eval_packedFormula_of_prefix_witness_circuit hH_iff hsat C hcomp W
      (eval_hardwirePrefixB2 (delimit x) C)⟩
  have hlen := length_delimit x
  change 2 + C.size ≤
    c_W * (2 * x.length + 1 + packedWidthR (spec.layout x) spec.D.pairs.length + 1) + 2
  nlinarith

/-- Every language in `NTIME(2 ^ n)` admits a bit-packed quasilinear `PackedSpec` reduction. -/
private theorem exists_packedSpec_of_mem_NTIME_two_pow {H : Set (List Bool)}
    (hH : H ∈ NTIME encBits (fun n => 2 ^ n)) :
    ∃ (spec : PackedSpec) (c_spec : ℕ),
      (∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
        x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) ∧
      (∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable) := by
  obtain ⟨c₁, c₂, hH⟩ := hH
  obtain ⟨k, State, hfin, ntm, hs, hdec⟩ := hH.exists_sweepsInput
  let _ : Fintype State := Fintype.ofFinite State
  set κ := c₁ + c₂ + 2 with hκ
  set D := machineData ntm with hD
  let spec : PackedSpec := ⟨k, stWidth State, κ, D, fun n => machineData_fits ntm (n + κ)⟩
  obtain ⟨c', hc'⟩ := Layout.exists_variableBits_le k (stWidth State) κ D.pairs.length
  have htime : ∀ n, 2 * n + 2 + (c₁ * 2 ^ n + c₂) < (layoutOf k State (n + κ)).N :=
    fun _ => sweptTime_lt_layoutOf_N Nat.lt_two_pow_self le_rfl hκ.ge
  refine ⟨spec, max 5 (c' + 5), fun x => ?_, fun x => ?_⟩
  · have h1 := packedWidthR_le_variableBits_add (spec.layout x) D.pairs.length
    have h2 := hc' x.length
    have h5 : 5 ≤ max 5 (c' + 5) := le_max_left _ _
    have hc5 : c' + 5 ≤ max 5 (c' + 5) := le_max_right _ _
    have hmul : 5 * Nat.log 2 (x.length + 2) ≤ max 5 (c' + 5) * Nat.log 2 (x.length + 2) :=
      Nat.mul_le_mul_right _ h5
    dsimp only [spec, PackedSpec.layout] at h1 ⊢
    omega
  · obtain ⟨hrun, hmem⟩ := hdec x
    rw [hmem, satisfiable_packedFormula_iff (spec.layout x) D (x[·]?) (spec.fits x.length)]
    change ntm.Accepts x ↔ (Layout.formula (layoutOf k State (x.length + κ)) D (x[·]?)).Satisfiable
    rw [Layout.satisfiable_formula_iff _ _ _ (machineData_fits ntm (x.length + κ))]
    exact (Layout.sat_iff_accepts hs hrun (htime x.length)).symm

/-- Single-spec `NTIME` simulation step from
`(spec.toReduction hH_iff).witnessLanguage ∈ LinearSize` and
`CoNondetDecidableInSubexpTime ThreeSAT`. -/
private theorem mem_NTIME_of_witness_mem_linearSize
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (hWitLin : ((spec.toReduction hH_iff).witnessLanguage : Set (List Bool)) ∈
      LinearSize (fullInterpretation (k := 2)))
    (h3SAT : CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars) :
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / 8)) := by
  obtain ⟨c_W, hLin⟩ := hWitLin
  obtain ⟨C_s, hCs⟩ := exists_witnessSizeBudget_linear spec c_spec c_W hr_le
  let A_lin : ℕ := 1 + 12 * c_W
  let δ : ℝ := (1 / 2 : ℝ) / (A_lin : ℝ)
  have hA_pos : (0 : ℝ) < (A_lin : ℝ) := by dsimp only [A_lin]; positivity
  have hδ_pos : 0 < δ := div_pos (by norm_num) hA_pos
  have hKSAT3 : CoNondetDecidableInExpTime (KSAT (2 + 1)) encCNF CNF.numVars δ := by
    have h := h3SAT δ hδ_pos
    have heq : KSAT (2 + 1) = ThreeSAT := rfl
    rwa [heq]
  have hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      δ * (((spec.layout x).τ + 3 * witnessCutBudget spec c_W 1 1 x : ℕ) : ℝ) ≤
        (1 - 2 / (4 : ℝ)) * (x.length : ℝ) + C₀ := by
    refine ⟨spec.κ + 1 + 3 * C_s, fun x => ?_⟩
    have hm_eq : (spec.layout x).τ = x.length + (spec.κ + 1) := by
      simp only [PackedSpec.layout, Layout.τ]; omega
    have hcut_eq : witnessCutBudget spec c_W 1 1 x = witnessSizeBudget spec c_W x := by
      simp [witnessCutBudget]
    have hV_le : (spec.layout x).τ + 3 * witnessCutBudget spec c_W 1 1 x ≤
        A_lin * x.length + (spec.κ + 1 + 3 * C_s) := by
      rw [hm_eq, hcut_eq]
      have := hCs x
      dsimp only [A_lin]; nlinarith
    have hδ_le1 : δ ≤ 1 := by
      dsimp only [δ, A_lin]
      rw [div_le_one hA_pos]
      have : (1 : ℝ) ≤ ((1 + 12 * c_W : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + 12 * c_W)
      linarith
    calc δ * (((spec.layout x).τ + 3 * witnessCutBudget spec c_W 1 1 x : ℕ) : ℝ)
        ≤ δ * ((A_lin * x.length + (spec.κ + 1 + 3 * C_s) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hV_le) hδ_pos.le
      _ = (δ * (A_lin : ℝ)) * (x.length : ℝ) + δ * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          push_cast; ring
      _ = (1 / 2 : ℝ) * (x.length : ℝ) + δ * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          dsimp only [δ]; rw [div_mul_cancel₀ _ hA_pos.ne']
      _ ≤ (1 - 2 / (4 : ℝ)) * (x.length : ℝ) + ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          have : δ * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) ≤ 1 * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hδ_le1 (Nat.cast_nonneg _)
          linarith
  have hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
        (Cut : Finset (Fin W.size)),
        W.size ≤ witnessSizeBudget spec c_W x ∧
        Cut.card ≤ witnessCutBudget spec c_W 1 1 x ∧
        (∀ w : Wire (packedWidthR (spec.layout x) spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ 1) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ 2) ∧
        (packedFormula (spec.layout x) spec.D (x[·]?)).eval
          (fun v => W.eval (fullInterpretation (k := 2))
            (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true := by
    intro x hxH
    obtain ⟨C, hcomp, hsz⟩ :=
      hLin ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length)
    obtain ⟨hW_sz, -, hsat⟩ :=
      exists_hardwired_witness_circuit hH_iff ((hH_iff x).mp hxH) C hcomp hsz
    let W := hardwirePrefixB2 (delimit x) C
    refine ⟨W, Finset.univ, hW_sz, ?_, ?_, ?_, hsat⟩
    · simp only [Finset.card_univ, Fintype.card_fin, witnessCutBudget, Nat.div_one, Nat.mul_one]
      exact hW_sz
    · intro w
      cases w with
      | input i => rw [residualWireDep_input, Finset.card_singleton]
      | gate j =>
        rw [residualWireDep_gate_of_mem W Finset.univ (Finset.mem_univ j), Finset.card_singleton]
    · intro j _
      unfold gateCheckWireDep
      refine Finset.card_biUnion_le.trans ?_
      have h1 : ∑ a : Fin ((fullSignature 2 Bool).Arity (W.program.lines j).op),
          (residualWireDep W Finset.univ ((W.program.lines j).wires a)).card ≤
          ∑ _a : Fin ((fullSignature 2 Bool).Arity (W.program.lines j).op), 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        cases (W.program.lines j).wires a with
        | input i => rw [residualWireDep_input, Finset.card_singleton]
        | gate k =>
          rw [residualWireDep_gate_of_mem W Finset.univ (Finset.mem_univ k), Finset.card_singleton]
      refine h1.trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      cases (W.program.lines j).op <;> simp [fullSignature]
  exact mem_NTIME_of_cutBounded_witness spec hH_iff 1 2 1 1 c_W 4
    le_rfl (by omega) le_rfl hδ_pos.le hKSAT3 hrate hwit

/-- Shared single-spec `NTIME` simulation step from any linear-size cut-bounded `B₂` witness
family with cut factor `B_cut`, divisor `D_cut ≥ 1` satisfying
`(24 * c_W * B_cut) / min ε (1 / 2) < D_cut`, and dependency bounds `1 ≤ K_dep ≤ K_chk`. -/
private theorem mem_NTIME_of_linear_cutBounded_witness
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec c_W B_cut D_cut K_dep K_chk : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    {ε : ℝ} (hε : 0 < ε)
    (hKSAT : ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε))
    (hD_pos : 1 ≤ D_cut)
    (hD_gt : (24 * (c_W : ℝ) * (B_cut : ℝ)) / min ε (1 / 2) < (D_cut : ℝ))
    (hKdep : 1 ≤ K_dep) (hKchk : K_dep ≤ K_chk)
    (hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool) (packedWidthR (spec.layout x) spec.D.pairs.length) 1)
        (Cut : Finset (Fin W.size)),
        W.size ≤ witnessSizeBudget spec c_W x ∧
        Cut.card ≤ witnessCutBudget spec c_W B_cut D_cut x ∧
        (∀ w : Wire (packedWidthR (spec.layout x) spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ K_dep) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ K_chk) ∧
        (packedFormula (spec.layout x) spec.D (x[·]?)).eval
          (fun v => W.eval (fullInterpretation (k := 2))
            (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true) :
    let M := max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  intro M
  obtain ⟨C_s, hCs⟩ := exists_witnessSizeBudget_linear spec c_spec c_W hr_le
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 2)
  have hδ_nonneg : 0 ≤ 1 - ε' := by linarith
  have hδ_le1 : 1 - ε' ≤ 1 := by linarith
  have hM4 : 4 ≤ M := le_max_left _ _
  have hM_gt : 4 / ε' < (M : ℝ) := by
    have h1 : 4 / ε' ≤ (Nat.ceil (4 / ε') : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / ε') + 1 : ℕ) ≤ M := le_max_right _ _
    have h2R : (Nat.ceil (4 / ε') : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
    linarith
  have h2divM : 2 / (M : ℝ) < ε' / 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    rw [div_lt_div_iff₀ hMpos (by norm_num)]
    have := (div_lt_iff₀ hε'_pos).mp hM_gt
    linarith
  have hKSAT_k : CoNondetDecidableInExpTime (KSAT (K_chk + 1)) encCNF CNF.numVars (1 - ε') :=
    (hKSAT (K_chk + 1)).mono (by linarith)
  have hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      (1 - ε') * (((spec.layout x).τ + 3 * witnessCutBudget spec c_W B_cut D_cut x : ℕ) : ℝ) ≤
        (1 - 2 / (M : ℝ)) * (x.length : ℝ) + C₀ := by
    refine ⟨spec.κ + 1 + 3 * C_s * B_cut, fun x => ?_⟩
    have hm_eq : (spec.layout x).τ = x.length + (spec.κ + 1) := by
      simp only [PackedSpec.layout, Layout.τ]; omega
    have hD_rpos : (0 : ℝ) < (D_cut : ℝ) := by positivity
    have hcut_r : ((witnessCutBudget spec c_W B_cut D_cut x : ℕ) : ℝ) ≤
        ((4 * c_W * x.length + C_s : ℕ) : ℝ) / (D_cut : ℝ) * (B_cut : ℝ) := by
      have hdiv_nat : (witnessSizeBudget spec c_W x / D_cut) * D_cut ≤ 4 * c_W * x.length + C_s :=
        (Nat.div_mul_le_self _ _).trans (hCs x)
      have hdiv_r : ((witnessSizeBudget spec c_W x / D_cut : ℕ) : ℝ) ≤
          ((4 * c_W * x.length + C_s : ℕ) : ℝ) / (D_cut : ℝ) := by
        rw [le_div_iff₀ hD_rpos]
        exact_mod_cast hdiv_nat
      dsimp only [witnessCutBudget]
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hdiv_r (Nat.cast_nonneg _)
    have hslope : 12 * (c_W : ℝ) * (B_cut : ℝ) / (D_cut : ℝ) ≤ ε' / 2 := by
      rw [div_le_div_iff₀ hD_rpos (by norm_num)]
      have := (div_lt_iff₀ hε'_pos).mp hD_gt
      linarith
    have h3cut_r : 3 * ((witnessCutBudget spec c_W B_cut D_cut x : ℕ) : ℝ) ≤
        (ε' / 2) * (x.length : ℝ) + ((3 * C_s * B_cut : ℕ) : ℝ) := by
      have h1 : 3 * (((4 * c_W * x.length + C_s : ℕ) : ℝ) / (D_cut : ℝ) * (B_cut : ℝ)) =
          (12 * (c_W : ℝ) * (B_cut : ℝ) / (D_cut : ℝ)) * (x.length : ℝ) +
          (3 * (C_s : ℝ) * (B_cut : ℝ)) / (D_cut : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
      have hD_ge1 : (1 : ℝ) ≤ (D_cut : ℝ) := by exact_mod_cast hD_pos
      have h2 : (3 * (C_s : ℝ) * (B_cut : ℝ)) / (D_cut : ℝ) ≤
          3 * (C_s : ℝ) * (B_cut : ℝ) :=
        div_le_self (by positivity) hD_ge1
      have h3 := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg x.length)
      have h4 := mul_le_mul_of_nonneg_left hcut_r (by norm_num : (0 : ℝ) ≤ 3)
      have hcast_rhs : ((3 * C_s * B_cut : ℕ) : ℝ) = 3 * (C_s : ℝ) * (B_cut : ℝ) := by
        push_cast; ring
      rw [hcast_rhs]
      linarith
    have hV_r : (((spec.layout x).τ + 3 * witnessCutBudget spec c_W B_cut D_cut x : ℕ) : ℝ) ≤
        (1 + ε' / 2) * (x.length : ℝ) + ((spec.κ + 1 + 3 * C_s * B_cut : ℕ) : ℝ) := by
      rw [hm_eq]
      push_cast at h3cut_r ⊢
      linarith
    have hprod_slope : (1 - ε') * (1 + ε' / 2) ≤ 1 - 2 / (M : ℝ) := by nlinarith
    calc (1 - ε') * (((spec.layout x).τ + 3 * witnessCutBudget spec c_W B_cut D_cut x : ℕ) : ℝ)
        ≤ (1 - ε') * ((1 + ε' / 2) * (x.length : ℝ) +
            ((spec.κ + 1 + 3 * C_s * B_cut : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hV_r hδ_nonneg
      _ = ((1 - ε') * (1 + ε' / 2)) * (x.length : ℝ) +
          (1 - ε') * ((spec.κ + 1 + 3 * C_s * B_cut : ℕ) : ℝ) := by ring
      _ ≤ (1 - 2 / (M : ℝ)) * (x.length : ℝ) + ((spec.κ + 1 + 3 * C_s * B_cut : ℕ) : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hprod_slope (Nat.cast_nonneg x.length)
          have h2 := mul_le_mul_of_nonneg_right hδ_le1
            (Nat.cast_nonneg (spec.κ + 1 + 3 * C_s * B_cut))
          linarith
  exact mem_NTIME_of_cutBounded_witness spec hH_iff K_dep K_chk B_cut D_cut
    c_W M hKdep hKchk hM4 hδ_nonneg hKSAT_k hrate hwit

/-- Single-spec `NTIME` simulation step from
`(spec.toReduction hH_iff).witnessLanguage ∈ BoundedTreewidthLinearSize tw` and
`∀ k, CoNondetDecidableInExpTime (KSAT k) (1 - ε)`. -/
private theorem mem_NTIME_of_witness_mem_boundedTreewidthLinearSize
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec tw : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (hWitTW : ((spec.toReduction hH_iff).witnessLanguage : Set (List Bool)) ∈
      BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw)
    {ε : ℝ} (hε : 0 < ε)
    (hKSAT : ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) :
    let M := max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  obtain ⟨c_W, hTW⟩ := hWitTW
  let B_tw : ℕ := tw + 3
  let L : ℕ := Nat.ceil ((24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2)) + 1
  have hL_gt : (24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2) < ((L + 1 : ℕ) : ℝ) := by
    have h1 : (24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2) ≤
        (Nat.ceil ((24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2)) : ℝ) + 1 ≤
        ((L + 1 : ℕ) : ℝ) := by
      dsimp only [L]; push_cast; linarith
    linarith
  refine mem_NTIME_of_linear_cutBounded_witness spec c_spec c_W B_tw (L + 1) (4 * L + 1) (8 * L + 2)
    hr_le hH_iff hε hKSAT (Nat.succ_pos L) hL_gt (by omega) (by omega) fun x hxH => ?_
  obtain ⟨C, hcomp, hsz, hC_tw⟩ :=
    hTW ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length)
  obtain ⟨hW_sz, hW_tw, hsat⟩ :=
    exists_hardwired_witness_circuit hH_iff ((hH_iff x).mp hxH) C hcomp hsz
  let W := hardwirePrefixB2 (delimit x) C
  have hW_tw' : HasTreewidthLe W (tw + 2) := hW_tw.trans (Nat.add_le_add_right hC_tw 2)
  have hW_fan : W.FanInAtMost 2 :=
    Program.fanInAtMost_iff.mpr fun j => by cases (W.program.lines j).op <;> simp [fullSignature]
  obtain ⟨Cut, hCut_card, -, hres_bd, hchk_bd⟩ :=
    exists_circuit_treewidth_separator W hW_fan hW_tw' L
  refine ⟨W, Cut, hW_sz, ?_, hres_bd, fun j _ => hchk_bd j, hsat⟩
  exact hCut_card.trans (Nat.mul_le_mul_right B_tw (Nat.div_le_div_right hW_sz))

/-! #### Public headlines: CGIMPS16 Theorem 1(1) and `¬NSETH` treewidth / Duffin-TTSP bounds -/

/-- **CGIMPS16 Theorem 1 part (1): `¬NETH → E^NP ⊄ SIZE(O(n))`**
([CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], Theorem 1 part (1); exact section/page
unverified against primary PDF): if `NETH` fails, there exists a language `L ∈ ENP encBits`
outside `LinearSize (fullInterpretation (k := 2))` (infinitely-often non-membership on `B₂` gate
count, with `2 ^ O(n)`-length `NP` oracle queries).

**Premise status.** `¬NETH` follows immediately from
`Cslib.Complexity.CountingNativeEndpoint.not_ETH` and `ETH_of_NETH` (via the non-peer-reviewed
fast-counting `¬ETH` chain for [OpenAI2026ETH]), so pairing this implication with those theorems
yields an unconditional `E^NP ⊄ SIZE(O(n))` statement; that unconditional statement is an open
problem in the literature and is only as reliable as that non-peer-reviewed root (this
conditional implication itself does not depend on it). -/
theorem exists_mem_ENP_notMem_linearSize_of_not_NETH (hnot : ¬NETH) :
    ∃ L ∈ ENP encBits, L ∉ LinearSize (fullInterpretation (k := 2)) := by
  have h3SAT : CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars :=
    not_not.mp (mt NETH_iff_not_coNondetDecidableInSubexpTime.mpr hnot)
  obtain ⟨k_h, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset hss
  obtain ⟨spec, c_spec, hr_le, hH_iff⟩ := exists_packedSpec_of_mem_NTIME_two_pow hH_mem
  refine ⟨(spec.toReduction hH_iff).witnessLanguage,
    (spec.toReduction hH_iff).witnessLanguage_mem_ENP, fun hLin => ?_⟩
  have hsim := mem_NTIME_of_witness_mem_linearSize spec c_spec hr_le hH_iff hLin h3SAT
  exact hH_not (NTIME_mono_of_eventually_le
    (eventually_two_pow_sub_div_le_div_pow k_h 8 (by decide)) hsim)

/-- **CGIMPS16 Theorem 1 part (1) on De Morgan circuits (`Cslib.Circuits.Boolean.SIZE`)**
([CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], Theorem 1 part (1); exact section/page
unverified against primary PDF): if `NETH` fails, there exists `L ∈ ENP encBits` not in
`SIZE(c * (n + 1))` for any constant `c`.

**Premise status.** `¬NETH` follows immediately from `CountingNativeEndpoint.not_ETH` and
`ETH_of_NETH` (via the non-peer-reviewed fast-counting `¬ETH` chain for [OpenAI2026ETH]); the
resulting unconditional `E^NP ⊄ SIZE(O(n))` statement is an open problem in the literature and
is only as reliable as that non-peer-reviewed root (this conditional implication itself does not
depend on it). -/
theorem exists_mem_ENP_notMem_deMorgan_linearSize_of_not_NETH (hnot : ¬NETH) :
    ∃ L ∈ ENP encBits, ∀ c : ℕ, L ∉ Cslib.Circuits.Boolean.SIZE (fun n => c * (n + 1)) := by
  obtain ⟨L, hL_ENP, hL_not⟩ := exists_mem_ENP_notMem_linearSize_of_not_NETH hnot
  exact ⟨L, hL_ENP, fun c hmem =>
    hL_not (linearSize_deMorgan_subset_fullBinary (mem_linearSize_deMorgan_iff.mpr ⟨c, hmem⟩))⟩

/-- Generic `¬NSETH → ∃ L ∈ E^NP, P L` diagonalization schema: if every bit-packed quasilinear
`PackedSpec` whose canonical witness language fails `P` yields a sub-`2 ^ n` `NTIME` simulation
from `CoNondetDecidableInExpTime (KSAT k) (1 - ε)`, then `¬NSETH` gives `∃ L ∈ ENP encBits, P L`.
-/
private theorem exists_mem_ENP_of_not_NSETH_of_sim (P : Set (List Bool) → Prop) (hnot : ¬NSETH)
    (hsim : ∀ (H : Set (List Bool)) (spec : PackedSpec) (c_spec : ℕ),
      (∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
        x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) →
      ∀ (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable),
      ¬P (spec.toReduction hH_iff).witnessLanguage →
      ∀ (ε : ℝ), 0 < ε →
      (∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) →
      H ∈ NTIME encBits
        (fun n => 2 ^ (n - n / (2 * max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1))))) :
    ∃ L ∈ ENP encBits, P L := by
  have ⟨ε, hε, hKSAT⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε) := by
    simp only [NSETH, not_forall, not_exists, not_not, exists_prop] at hnot
    exact hnot
  obtain ⟨k_h, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset hss
  obtain ⟨spec, c_spec, hr_le, hH_iff⟩ := exists_packedSpec_of_mem_NTIME_two_pow hH_mem
  refine ⟨(spec.toReduction hH_iff).witnessLanguage,
    (spec.toReduction hH_iff).witnessLanguage_mem_ENP,
    by_contra fun hnotP => ?_⟩
  exact hH_not (NTIME_mono_of_eventually_le
    (eventually_two_pow_sub_div_le_div_pow k_h
      (2 * max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)) (by omega))
    (hsim H spec c_spec hr_le hH_iff hnotP ε hε hKSAT))

/-- **Bounded-treewidth `¬NSETH` lower bound: `¬NSETH → ∃ L ∈ E^NP, ∀ tw, L ∉ SIZE_{tw}(O(n))`**
(an undirected bounded-treewidth analogue after
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2); exact section/page
unverified against primary PDF): if `NSETH` fails, a single language `L ∈ ENP encBits` escapes
linear-size full-binary (`B₂`) circuits of every constant undirected gate-graph treewidth `tw`
simultaneously (infinitely-often non-membership).

**Model boundaries relative to CGIMPS16 and Valiant (1977) (full Theorem 1(2) remains open):**
1. `gateGraph` / `HasTreewidthLe` is built on **gates only** (`Fin C.size`, inputs excluded),
   whereas [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] and [Valiant1977] include input
   nodes. Excluding inputs can only reduce undirected `SimpleGraph.treewidth` (enlarging the
   bounded-treewidth class), so this lower bound is at least as strong as a bounded-treewidth
   bound on the full input+gate undirected graph.
2. This theorem is **not** a generalization of
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) for Valiant
   series-parallel (VSP) circuits. In [Valiant1977] and
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], a VSP circuit admits a
   *not-necessarily-injective* level labeling `ℓ : V → ℕ` (`(u, v) ∈ E → ℓ(u) < ℓ(v)`, no crossing
   wires `ℓ(u) < ℓ(u') < ℓ(v) < ℓ(v')`), so every synchronous layered circuit (`ℓ(v) = ℓ(u) + 1`)
   is Valiant SP. A linear-size (`< 2 n`-gate) synchronous `1`-subdivision of `K_{⌊√n⌋}` plus a
   binary OR tree is Valiant SP yet contains a `K_{⌊√n⌋}` minor in `gateGraph`, forcing
   `treewidth ≥ ⌊√n⌋ - 1 → ∞`. Consequently, `BoundedTreewidthLinearSize _ tw` does not contain
   linear-size Valiant SP circuits for any fixed `tw`, and full [Valiant1977] /
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) remains open.

**Premise status.** `¬NSETH` follows immediately from
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` and `SETH_of_NSETH` (via the
non-peer-reviewed fast-counting `¬ETH` chain for [OpenAI2026ETH]), so pairing this implication
with those theorems yields an unconditional `E^NP ⊄ SIZE_{tw}(O(n))` statement (for all `tw`);
that unconditional statement is an open problem in the literature and is only as reliable as that
non-peer-reviewed root (this conditional implication itself does not depend on it). -/
theorem exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH (hnot : ¬NSETH) :
    ∃ L ∈ ENP encBits, ∀ tw : ℕ,
      L ∉ BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw :=
  exists_mem_ENP_of_not_NSETH_of_sim
    (fun L => ∀ tw : ℕ, L ∉ BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw) hnot
    fun _H spec c_spec hr_le hH_iff hnotP _ε hε hKSAT => by
      obtain ⟨tw, htw⟩ := not_forall.mp hnotP
      exact mem_NTIME_of_witness_mem_boundedTreewidthLinearSize spec c_spec tw hr_le hH_iff
        (not_not.mp htw) hε hKSAT

/-- **Duffin two-terminal series-parallel (`tw ≤ 2`) `¬NSETH` lower bound**
(a Duffin-TTSP specialization of
`exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH` at `tw = 2`, analogous to—but
**not** proving—[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2)): if
`NSETH` fails, there exists `L ∈ ENP encBits` outside
`SeriesParallelLinearSize (fullInterpretation (k := 2))`, since every Duffin-TTSP subgraph has
canonical treewidth at most `2`.

**Model boundaries relative to CGIMPS16 and Valiant (1977) (full Theorem 1(2) remains open):**
1. `gateGraph` is built on **gates only** (`Fin C.size`, inputs excluded), whereas
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] and [Valiant1977] include input nodes.
   Excluding inputs preserves Duffin-TTSP subgraph membership (enlarging the Duffin-TTSP circuit
   class), so this lower bound is at least as strong as a Duffin-TTSP bound on the full input+gate
   undirected graph.
2. `IsSeriesParallel` means injective homomorphism into a Duffin two-terminal series-parallel
   (TTSP) graph (`treewidth ≤ 2`), whereas [Valiant1977] /
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) define Valiant
   series-parallel (VSP) circuits via a *not-necessarily-injective* level labeling `ℓ : V → ℕ`
   (`(u, v) ∈ E → ℓ(u) < ℓ(v)`, no crossing wires `ℓ(u) < ℓ(u') < ℓ(v) < ℓ(v')`). Non-injective
   Valiant labelings do **not** imply outerplanarity or `treewidth ≤ 2`: every synchronous layered
   circuit (`ℓ(v) = ℓ(u) + 1`) is Valiant SP, including a 16-gate `n = 4` witness with a `K₄`
   minor (`treewidth ≥ 3 > 2`, outside `IsSeriesParallel`) and linear-size `< 2 n`-gate circuits
   with `K_{⌊√n⌋}` minors (`treewidth ≥ ⌊√n⌋ - 1 → ∞`). Thus `SeriesParallelLinearSize` is
   strictly narrower on VSP circuits than [Valiant1977]'s class, and full [Valiant1977] /
   [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 part (2) remains open.

**Premise status.** `¬NSETH` follows immediately from `CountingNativeEndpoint.not_SETH` and
`SETH_of_NSETH` (via the non-peer-reviewed fast-counting `¬ETH` chain for [OpenAI2026ETH]); the
resulting unconditional Duffin-TTSP `E^NP` lower-bound statement is an open problem in the
literature and is only as reliable as that non-peer-reviewed root (this conditional implication
itself does not depend on it). -/
theorem exists_mem_ENP_notMem_seriesParallelLinearSize_of_not_NSETH (hnot : ¬NSETH) :
    ∃ L ∈ ENP encBits, L ∉ SeriesParallelLinearSize (fullInterpretation (k := 2)) := by
  obtain ⟨L, hL_ENP, hL_not⟩ :=
    exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH hnot
  exact ⟨L, hL_ENP, fun hSP =>
    hL_not 2 (seriesParallelLinearSize_subset_boundedTreewidthLinearSize _ hSP)⟩

end SimulationAndLowerBounds

end Cslib.Complexity
