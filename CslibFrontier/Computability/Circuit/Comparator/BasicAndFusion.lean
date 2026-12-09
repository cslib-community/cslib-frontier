/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Fusion.Semifilter
public import CslibFrontier.Computability.Circuit.Monotone.SwitchingNetwork
public import CslibFrontier.Computability.Circuit.SpanProgram.RankLowerBound
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Correctness
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Monotone.KrichevskiiThreshold
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparator Circuits, Submodular and Semifilter Fusion, and Directed Switching Compilation

This module formalizes fan-out-`1` comparator circuits (`Cslib.Circuits.Comparator`), following
Subramanian (1994), Cook, Filmus, and Lê (2014), Robere, Pitassi, Rossman, and Cook (2016), and
Gál and Robere (2020), together with their structural conservation laws, fusion lower-bound
interfaces, formula separations, and cyclic switching-network simulation:

1. **Comparator-circuit semantics, causal wire cones, and dead-wire compaction**:
   - Each comparator gate updates two distinct wires `(first, second)` to
     `(s first && s second, s first || s second)` while leaving all other wires unchanged.
   - Backward causal wire analysis (`activeWiresAux`, `activeWires`) bounds active input literals
     by `min inputWireCount (size + 1)` and compacts any circuit onto at most `size + 1` wires
     without increasing gate count or active literal multiplicity (`active_bounds_and_compact`).
2. **Hamming conservation, fan-out-`2` impossibility, `(1, 0)`-deficit, and KW routing**:
   - Every comparator gate preserves Hamming weight, enforces monotonic decrease of the `(1, 0)`
     disagreement set `(diff (g.apply s₁) (g.apply s₂)).card + anti.toNat = (diff s₁ s₂).card`
     with an injective Karchmer–Wigderson backward wire router, and rules out monotone fan-out-`2`
     copying of a single positive wire (`conservation_fanout_and_kwRouting`).
3. **Semifilter pair-cover and universal submodular wire fusion**:
   - Every monotone comparator circuit `C` admits a semifilter `Fusion.PairCover` of length `C.size`
     (`pairCoverComplexity_le_size`).
   - Every `ℕ`-valued submodular measure `μ` vanishing on constants is bounded at the output of `C`
     by the active literal-multiplicity sum (`submodular_le_sum_activeCounts`), yielding all-field
     two-sided and monotone witness-matrix rank bounds (`rank_le_sum_active_witnessSlices`, after
     [Razborov1990], [Gal2001], and Robere, Pitassi, Rossman, and Cook (2016)).
4. **Formula compilers, base class inclusions, and explicit formula separations**:
   - Polarity-tracking tree compilation embeds `NC¹ ⊆ ComparatorP ⊆ P/poly` and
     `mNC¹ ⊆ MonotoneCC ⊆ mP/poly` (`formula_compilers_and_class_inclusions`).
   - Explicit comparator circuits for `parity n` (`4 * (n - 1)` gates), `threshold n 2`
     (`2 * n - 3` gates), and `majority (2 ^ d)` (`d * (d + 1) * 2 ^ d / 4` gates via
     [Batcher1968]) separate comparator size from formula leaf size against [Khrapchenko1971],
     [Khrapchenko1971b], [Hansel1964], and [Krichevskii1964]
     (`parity_threshold_majority_comparator_separations`).
5. **Cyclic `S³`-Lyapunov `gatedCompare` compiler (`MonotoneNL ⊆ ComparatorP`)**:
   - Iterating `S ^ 3` rounds of the `4`-gate reversible token-pushing gadget `gatedCompare` over
     time-expanded state wires `Fin S × Fin S` compiles every directed monotone switching network
     into a polynomial-size comparator circuit, proving `MonotoneNL ⊆ ComparatorP` and
     `dirStConnBitsLang ∈ ComparatorP`
     (`exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset`).

## Main definitions

* `Cslib.Circuits.Comparator.WireInit`, `Cslib.Circuits.Comparator.ComparatorGate`,
  `Cslib.Circuits.Comparator.evalGates`, `Cslib.Circuits.Comparator.ComparatorCircuit`.
* `Cslib.Circuits.Comparator.ComparatorCircuit.activeWiresAux`,
  `Cslib.Circuits.Comparator.ComparatorCircuit.activeWires`,
  `Cslib.Circuits.Comparator.ComparatorCircuit.activePosCount`,
  `Cslib.Circuits.Comparator.ComparatorCircuit.activeNegCount`,
  `Cslib.Circuits.Comparator.ComparatorCircuit.activeInputWireCount`.
* `Cslib.Circuits.Comparator.ComparatorP`, `Cslib.Circuits.Comparator.MonotoneCC`.

## Main results

* `Cslib.Circuits.Comparator.ComparatorCircuit.active_bounds_and_compact`
* `Cslib.Circuits.Comparator.conservation_fanout_and_kwRouting`
* `Cslib.Circuits.Comparator.ComparatorCircuit.pairCoverComplexity_le_size`
* `Cslib.Circuits.Comparator.ComparatorCircuit.submodular_le_sum_activeCounts`
* `Cslib.Circuits.Comparator.ComparatorCircuit.rank_le_sum_active_witnessSlices`
* `Cslib.Circuits.Comparator.formula_compilers_and_class_inclusions`
* `Cslib.Circuits.Comparator.parity_threshold_majority_comparator_separations`
* `Cslib.Circuits.Comparator.exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset`

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
* [A. Gál, *A Characterization of Span Program Size and Improved Lower Bounds for Monotone Span
  Programs*][Gal2001]
* [G. Hansel, *Nombre minimal de contacts de fermeture nécessaires pour réaliser une fonction
  booléenne symétrique de n variables*][Hansel1964]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [V. M. Khrapchenko, *Complexity of the realization of a linear function in the class of
  Π-circuits*][Khrapchenko1971]
* [V. M. Khrapchenko, *Method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
* [R. E. Krichevskii, *Complexity of contact circuits realizing a function of logical
  algebra*][Krichevskii1964]
* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*][Potechin2017]
* [A. A. Razborov, *Applications of Matrix Methods to the Theory of Lower Bounds in Computational
  Complexity*][Razborov1990]
-/

public section

namespace Cslib.Circuits.Comparator

open Cslib Cslib.Circuits
open scoped BigOperators

/-- Initial signal on a wire of an `n`-input comparator circuit. -/
inductive WireInit (n : ℕ) where
  /-- Constant Boolean signal `b`. -/
  | const (b : Bool)
  /-- Positive input literal `x i`. -/
  | pos (i : Fin n)
  /-- Negated input literal `!(x i)`. -/
  | neg (i : Fin n)
  deriving DecidableEq

/-- Evaluate wire initializer `w` on input `x : BitString n`. -/
@[expose] def WireInit.eval {n : ℕ} (w : WireInit n) (x : BitString n) : Bool :=
  match w with | .const b => b | .pos i => x i | .neg i => !(x i)

/-- Monotonicity flag (no `.neg` literal). -/
@[expose] def WireInit.isMonotone {n : ℕ} : WireInit n → Bool
  | .const _ => true | .pos _ => true | .neg _ => false

/-- Input-wire flag (`.pos` or `.neg`). -/
@[expose] def WireInit.isInput {n : ℕ} : WireInit n → Bool
  | .const _ => false | .pos _ => true | .neg _ => true

/-- Fan-out-`1` comparator gate mapping
`(s first, s second) ↦ (s first && s second, s first || s second)`. -/
structure ComparatorGate (W : ℕ) where
  /-- Wire receiving the minimum (`&&`) output. -/
  first : Fin W
  /-- Wire receiving the maximum (`||`) output. -/
  second : Fin W
  /-- Distinctness of the two compared wires. -/
  ne : first ≠ second

/-- Single-gate state transition. -/
@[expose] def ComparatorGate.apply {W : ℕ} (g : ComparatorGate W) (s : Fin W → Bool) :
    Fin W → Bool :=
  fun w => if w = g.first then s g.first && s g.second
    else if w = g.second then s g.first || s g.second else s w

/-- Sequential evaluation of a comparator gate list. -/
@[expose] def evalGates {W : ℕ} : List (ComparatorGate W) → (Fin W → Bool) → (Fin W → Bool)
  | [], s => s
  | g :: gs, s => evalGates gs (g.apply s)

/-- An `n`-input comparator circuit over `wires` wires. -/
structure ComparatorCircuit (n : ℕ) where
  /-- Total number of wires. -/
  wires : ℕ
  /-- Initial literal or constant assigned to each wire. -/
  init : Fin wires → WireInit n
  /-- Sequential list of comparator gates. -/
  gates : List (ComparatorGate wires)
  /-- Designated output wire. -/
  out : Fin wires

/-! ### Private basic gate and wire lemmas -/

private theorem ComparatorGate.apply_first {W : ℕ} (g : ComparatorGate W) (s : Fin W → Bool) :
    g.apply s g.first = (s g.first && s g.second) := by
  simp [ComparatorGate.apply]

private theorem ComparatorGate.apply_second {W : ℕ} (g : ComparatorGate W) (s : Fin W → Bool) :
    g.apply s g.second = (s g.first || s g.second) := by
  simp [ComparatorGate.apply, g.ne.symm]

private theorem ComparatorGate.apply_of_ne {W : ℕ} (g : ComparatorGate W) (s : Fin W → Bool)
    {w : Fin W} (h₁ : w ≠ g.first) (h₂ : w ≠ g.second) :
    g.apply s w = s w := by
  simp [ComparatorGate.apply, h₁, h₂]

/-- Sequential evaluation of concatenated comparator gate lists composes left-to-right. -/
theorem evalGates_append {W : ℕ} (gs₁ gs₂ : List (ComparatorGate W)) (s : Fin W → Bool) :
    evalGates (gs₁ ++ gs₂) s = evalGates gs₂ (evalGates gs₁ s) := by
  induction gs₁ generalizing s with
  | nil => rfl
  | cons g rest ih => exact ih (g.apply s)

private theorem WireInit.eval_mono {n : ℕ} {w : WireInit n} (hw : w.isMonotone = true)
    {x y : BitString n} (hxy : x ≤ y) : w.eval x ≤ w.eval y := by
  cases w with
  | const b => exact le_rfl
  | pos i => exact hxy i
  | neg i => simp [WireInit.isMonotone] at hw

private theorem ComparatorGate.apply_mono {W : ℕ} (g : ComparatorGate W) {s₁ s₂ : Fin W → Bool}
    (hs : ∀ w, s₁ w ≤ s₂ w) (w : Fin W) : g.apply s₁ w ≤ g.apply s₂ w := by
  by_cases h1 : w = g.first
  · subst h1
    simp only [apply_first]
    have ha := hs g.first
    have hb := hs g.second
    revert ha hb
    cases s₁ g.first <;> cases s₁ g.second <;> cases s₂ g.first <;> cases s₂ g.second <;> decide
  · by_cases h2 : w = g.second
    · subst h2
      simp only [apply_second]
      have ha := hs g.first
      have hb := hs g.second
      revert ha hb
      cases s₁ g.first <;> cases s₁ g.second <;> cases s₂ g.first <;> cases s₂ g.second <;> decide
    · rw [apply_of_ne g s₁ h1 h2, apply_of_ne g s₂ h1 h2]
      exact hs w

private theorem evalGates_mono {W : ℕ} (gs : List (ComparatorGate W)) {s₁ s₂ : Fin W → Bool}
    (hs : ∀ w, s₁ w ≤ s₂ w) : ∀ w, evalGates gs s₁ w ≤ evalGates gs s₂ w := by
  induction gs generalizing s₁ s₂ with
  | nil => exact hs
  | cons g rest ih => exact ih (g.apply_mono hs)

namespace ComparatorCircuit

variable {n : ℕ} (C : ComparatorCircuit n)

/-- Gate count `C.gates.length`. -/
@[expose] def size : ℕ := C.gates.length

/-- Syntactic monotonicity (`∀ w, (C.init w).isMonotone = true`). -/
@[expose] def IsMonotone : Prop := ∀ w : Fin C.wires, (C.init w).isMonotone = true

/-- Terminal state across all `C.wires` wires on `x`. -/
@[expose] def evalState (x : BitString n) : Fin C.wires → Bool :=
  evalGates C.gates fun w => (C.init w).eval x

/-- Output value at wire `C.out`. -/
@[expose] def eval (x : BitString n) : Bool := C.evalState x C.out

/-- Pointwise computation of `f : BooleanFunction n`. -/
@[expose] def Computes (f : BooleanFunction n) : Prop := ∀ x : BitString n, C.eval x = f x

/-- Number of input-initialized wires. -/
@[expose] def inputWireCount : ℕ := (Finset.univ.filter fun w => (C.init w).isInput = true).card

/-- Backward causal wire cone of `S` through `gates`. -/
@[expose] def activeWiresAux {W : ℕ} : List (ComparatorGate W) → Finset (Fin W) → Finset (Fin W)
  | [], S => S
  | g :: gs, S =>
    let S' := activeWiresAux gs S
    if g.first ∈ S' ∨ g.second ∈ S' then insert g.first (insert g.second S') else S'

/-- Initial wires in the backward cone of `C.out`. -/
@[expose] def activeWires : Finset (Fin C.wires) := activeWiresAux C.gates {C.out}

/-- Active positive wire multiplicity of variable `i`. -/
@[expose] def activePosCount (i : Fin n) : ℕ :=
  (C.activeWires.filter fun w => C.init w = .pos i).card

/-- Active negated wire multiplicity of variable `i`. -/
@[expose] def activeNegCount (i : Fin n) : ℕ :=
  (C.activeWires.filter fun w => C.init w = .neg i).card

/-- Total active literal wires. -/
@[expose] def activeInputWireCount : ℕ := ∑ i : Fin n, (C.activePosCount i + C.activeNegCount i)

/-- Every target wire remains in its backward causal cone. -/
theorem subset_activeWiresAux {W : ℕ} (gs : List (ComparatorGate W)) (S : Finset (Fin W)) :
    S ⊆ activeWiresAux gs S := by
  induction gs with
  | nil => exact Finset.Subset.refl S
  | cons g rest ih =>
    dsimp only [activeWiresAux]
    split_ifs
    · exact ih.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
    · exact ih

private theorem card_activeWiresAux_le {W : ℕ} (gs : List (ComparatorGate W))
    (S : Finset (Fin W)) : (activeWiresAux gs S).card ≤ S.card + gs.length := by
  induction gs with
  | nil => simp [activeWiresAux]
  | cons g rest ih =>
    dsimp only [activeWiresAux]
    set S' := activeWiresAux rest S
    split_ifs with h
    · rcases h with hf | hs
      · have heq : insert g.first (insert g.second S') = insert g.second S' := by
          rw [Finset.insert_comm, Finset.insert_eq_of_mem hf]
        rw [heq]
        have hc := Finset.card_insert_le g.second S'
        simp only [List.length_cons]
        omega
      · rw [Finset.insert_eq_of_mem hs]
        have hc := Finset.card_insert_le g.first S'
        simp only [List.length_cons]
        omega
    · simp only [List.length_cons]
      omega

private theorem evalGates_eq_on_activeWiresAux {W : ℕ} (gs : List (ComparatorGate W))
    (S : Finset (Fin W)) {s₁ s₂ : Fin W → Bool}
    (hs : ∀ w ∈ activeWiresAux gs S, s₁ w = s₂ w) :
    ∀ w ∈ S, evalGates gs s₁ w = evalGates gs s₂ w := by
  induction gs generalizing s₁ s₂ with
  | nil => exact hs
  | cons g rest ih =>
    refine ih fun w hw => ?_
    have hsub : activeWiresAux rest S ⊆ activeWiresAux (g :: rest) S := by
      dsimp only [activeWiresAux]
      split_ifs
      · exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      · exact Finset.Subset.refl _
    by_cases h1 : w = g.first
    · subst h1
      have hact : g.first ∈ activeWiresAux rest S ∨ g.second ∈ activeWiresAux rest S := Or.inl hw
      have hmem1 : g.first ∈ activeWiresAux (g :: rest) S := by
        simp [activeWiresAux, hact]
      have hmem2 : g.second ∈ activeWiresAux (g :: rest) S := by
        simp [activeWiresAux, hact]
      simp only [ComparatorGate.apply_first, hs _ hmem1, hs _ hmem2]
    · by_cases h2 : w = g.second
      · subst h2
        have hact : g.first ∈ activeWiresAux rest S ∨ g.second ∈ activeWiresAux rest S := Or.inr hw
        have hmem1 : g.first ∈ activeWiresAux (g :: rest) S := by
          simp [activeWiresAux, hact]
        have hmem2 : g.second ∈ activeWiresAux (g :: rest) S := by
          simp [activeWiresAux, hact]
        simp only [ComparatorGate.apply_second, hs _ hmem1, hs _ hmem2]
      · rw [ComparatorGate.apply_of_ne g s₁ h1 h2, ComparatorGate.apply_of_ne g s₂ h1 h2]
        exact hs w (hsub hw)

/-- Gates in `gs` that lie in the backward causal cone of `S`. -/
@[expose] def activeGatesAux {W : ℕ} :
    List (ComparatorGate W) → Finset (Fin W) → List (ComparatorGate W)
  | [], _ => []
  | g :: gs, S =>
    let S' := activeWiresAux gs S
    if g.first ∈ S' ∨ g.second ∈ S' then g :: activeGatesAux gs S else activeGatesAux gs S

/-- Backward-cone gate pruning never increases gate count. -/
theorem length_activeGatesAux_le {W : ℕ} (gs : List (ComparatorGate W))
    (S : Finset (Fin W)) : (activeGatesAux gs S).length ≤ gs.length := by
  induction gs with
  | nil => simp [activeGatesAux]
  | cons g rest ih =>
    dsimp only [activeGatesAux]
    split_ifs <;> simp only [List.length_cons] <;> omega

/-- Both endpoints of any backward-active gate lie in the backward active cone. -/
theorem mem_activeWiresAux_of_mem_activeGatesAux {W : ℕ} (gs : List (ComparatorGate W))
    (S : Finset (Fin W)) {g : ComparatorGate W} (hg : g ∈ activeGatesAux gs S) :
    g.first ∈ activeWiresAux gs S ∧ g.second ∈ activeWiresAux gs S := by
  induction gs with
  | nil => simp [activeGatesAux] at hg
  | cons g₀ rest ih =>
    dsimp only [activeGatesAux] at hg
    dsimp only [activeWiresAux]
    split_ifs at hg with hact
    · simp only [hact, ↓reduceIte]
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      · obtain ⟨hf, hs⟩ := ih hmem
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hf),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)⟩
    · simp only [hact, ↓reduceIte]
      exact ih hg

/-- Evaluating only backward-active gates preserves the output on every target wire in `S`. -/
theorem evalGates_activeGatesAux_eq {W : ℕ} (gs : List (ComparatorGate W))
    (S : Finset (Fin W)) (s : Fin W → Bool) :
    ∀ w ∈ S, evalGates (activeGatesAux gs S) s w = evalGates gs s w := by
  induction gs generalizing s with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro w hw
    dsimp only [activeGatesAux, evalGates]
    split_ifs with hact
    · exact ih (g.apply s) w hw
    · rw [ih s w hw]
      refine evalGates_eq_on_activeWiresAux rest S (fun u hu => ?_) w hw
      have h1 : u ≠ g.first := fun heq => hact (Or.inl (heq ▸ hu))
      have h2 : u ≠ g.second := fun heq => hact (Or.inr (heq ▸ hu))
      exact (ComparatorGate.apply_of_ne g s h1 h2).symm

private theorem activeInputWireCount_eq_card_filter :
    C.activeInputWireCount =
      (C.activeWires.filter fun w => (C.init w).isInput = true).card := by
  have hpoint (w : Fin C.wires) :
      (∑ i : Fin n, ((if C.init w = .pos i then 1 else 0) +
        (if C.init w = .neg i then 1 else 0))) =
      if (C.init w).isInput = true then 1 else 0 := by
    rw [Finset.sum_add_distrib]
    cases hw : C.init w <;> simp [WireInit.isInput]
  calc C.activeInputWireCount
      = ∑ i : Fin n, (∑ w ∈ C.activeWires, (if C.init w = .pos i then 1 else 0) +
          ∑ w ∈ C.activeWires, (if C.init w = .neg i then 1 else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [activePosCount, activeNegCount, Finset.card_filter, Finset.card_filter]
    _ = ∑ i : Fin n, ∑ w ∈ C.activeWires,
          ((if C.init w = .pos i then 1 else 0) + (if C.init w = .neg i then 1 else 0)) := by
        refine Finset.sum_congr rfl fun _ _ => (Finset.sum_add_distrib).symm
    _ = ∑ w ∈ C.activeWires, ∑ i : Fin n,
          ((if C.init w = .pos i then 1 else 0) + (if C.init w = .neg i then 1 else 0)) :=
        Finset.sum_comm
    _ = ∑ w ∈ C.activeWires, if (C.init w).isInput = true then 1 else 0 :=
        Finset.sum_congr rfl fun w _ => hpoint w
    _ = (C.activeWires.filter fun w => (C.init w).isInput = true).card :=
        (Finset.card_filter _ _).symm

/-- Monotonicity, active-wire bounds `≤ min inputWireCount (size + 1)`, and dead-wire compaction. -/
theorem active_bounds_and_compact :
    (C.IsMonotone → Monotone C.eval) ∧
    C.activeInputWireCount ≤ C.inputWireCount ∧ C.inputWireCount ≤ C.wires ∧
    C.activeInputWireCount ≤ C.size + 1 ∧
    ∃ C' : ComparatorCircuit n,
      (∀ x, C'.eval x = C.eval x) ∧ (C.IsMonotone → C'.IsMonotone) ∧
      C'.wires ≤ C.size + 1 ∧ C'.size ≤ C.size ∧ C'.inputWireCount ≤ C.activeInputWireCount := by
  have hmono : C.IsMonotone → Monotone C.eval := by
    intro hC x y hxy
    exact evalGates_mono C.gates (fun w => WireInit.eval_mono (hC w) hxy) C.out
  have hact_card : C.activeWires.card ≤ C.size + 1 := by
    have hc := card_activeWiresAux_le C.gates {C.out}
    simpa [activeWires, size, Nat.add_comm] using hc
  have hact_le_in : C.activeInputWireCount ≤ C.inputWireCount := by
    rw [C.activeInputWireCount_eq_card_filter, inputWireCount]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hin_le_w : C.inputWireCount ≤ C.wires :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  have hact_le_sz : C.activeInputWireCount ≤ C.size + 1 := by
    rw [C.activeInputWireCount_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans hact_card
  refine ⟨hmono, hact_le_in, hin_le_w, hact_le_sz, ?_⟩
  let e : Fin C.activeWires.card ≃o ↥C.activeWires := C.activeWires.orderIsoOfFin rfl
  let ags := activeGatesAux C.gates {C.out}
  let mapGate (g : {g // g ∈ ags}) : ComparatorGate C.activeWires.card :=
    have hmem := mem_activeWiresAux_of_mem_activeGatesAux C.gates {C.out} g.property
    { first := e.symm ⟨g.val.first, hmem.1⟩
      second := e.symm ⟨g.val.second, hmem.2⟩
      ne := fun heq => g.val.ne (congrArg Subtype.val (e.symm.injective heq)) }
  have hout_mem : C.out ∈ C.activeWires :=
    subset_activeWiresAux C.gates {C.out} (Finset.mem_singleton_self C.out)
  let C' : ComparatorCircuit n :=
    { wires := C.activeWires.card
      init := fun u => C.init (e u).val
      gates := ags.attach.map mapGate
      out := e.symm ⟨C.out, hout_mem⟩ }
  refine ⟨C', ?_, ?_, hact_card, ?_, ?_⟩
  · intro x
    have hequiv : ∀ (l : List {g // g ∈ ags}) (s : Fin C.wires → Bool) (s' : Fin C'.wires → Bool),
        (∀ u, s' u = s (e u).val) →
        ∀ u, evalGates (l.map mapGate) s' u = evalGates (l.map Subtype.val) s (e u).val := by
      intro l
      induction l with
      | nil => intro s s' hss u; exact hss u
      | cons g rest ih =>
        intro s s' hss u
        refine ih (g.val.apply s) ((mapGate g).apply s') (fun v => ?_) u
        have hf : (e (mapGate g).first).val = g.val.first := by simp [mapGate]
        have hs : (e (mapGate g).second).val = g.val.second := by simp [mapGate]
        have hvf : (v = (mapGate g).first) ↔ ((e v).val = g.val.first) := by
          constructor
          · rintro rfl; exact hf
          · intro hv
            apply e.injective
            exact Subtype.ext (hv.trans hf.symm)
        have hvs : (v = (mapGate g).second) ↔ ((e v).val = g.val.second) := by
          constructor
          · rintro rfl; exact hs
          · intro hv
            apply e.injective
            exact Subtype.ext (hv.trans hs.symm)
        simp only [ComparatorGate.apply, hvf, hvs, hss, hf, hs]
    have h1 := hequiv ags.attach (fun w => (C.init w).eval x) (fun u => (C'.init u).eval x)
      (fun _ => rfl) C'.out
    rw [List.attach_map_subtype_val] at h1
    have h2 : (e C'.out).val = C.out := by simp [C']
    change evalGates (ags.attach.map mapGate) (fun u => (C'.init u).eval x) C'.out =
      evalGates C.gates (fun w => (C.init w).eval x) C.out
    rw [h1, h2]
    exact evalGates_activeGatesAux_eq C.gates {C.out} _ C.out (Finset.mem_singleton_self C.out)
  · intro hC u
    exact hC (e u).val
  · simp only [size, C', List.length_map, List.length_attach]
    exact length_activeGatesAux_le C.gates {C.out}
  · rw [C.activeInputWireCount_eq_card_filter]
    have hbij : (Finset.univ.filter fun u : Fin C'.wires => (C'.init u).isInput = true).card =
        (C.activeWires.filter fun w => (C.init w).isInput = true).card := by
      refine Finset.card_bij (fun u _ => (e u).val) (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_)
        (fun w hw => ?_)
      · rw [Finset.mem_filter] at hu ⊢
        exact ⟨(e u).property, hu.2⟩
      · exact e.injective (Subtype.ext h)
      · rw [Finset.mem_filter] at hw
        exact ⟨e.symm ⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [C', hw.2]⟩,
          by simp⟩
    exact hbij.le

end ComparatorCircuit

/-- Non-uniform comparator class `ComparatorP` (`CC/poly`). -/
@[expose] def ComparatorP : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ComparatorCircuit n, C.Computes (L.slice n) ∧ C.wires ≤ s n ∧ C.size ≤ s n}

/-- Non-uniform monotone comparator class `MonotoneCC` (`mCC/poly`). -/
@[expose] def MonotoneCC : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
    ∀ n, ∃ C : ComparatorCircuit n,
      C.IsMonotone ∧ C.Computes (L.slice n) ∧ C.wires ≤ s n ∧ C.size ≤ s n}

/-! ### Conservation, fan-out impossibility, `(1, 0)`-deficit, and KW routing -/

private theorem sum_toNat_apply {W : ℕ} (g : ComparatorGate W) (s : Fin W → Bool) :
    (∑ w : Fin W, (g.apply s w).toNat) = ∑ w : Fin W, (s w).toNat := by
  let pair : Finset (Fin W) := {g.first, g.second}
  rw [← Finset.sum_sdiff (Finset.subset_univ pair),
    ← Finset.sum_sdiff (s₁ := pair) (s₂ := Finset.univ) (Finset.subset_univ pair)]
  have hrest : ∑ w ∈ Finset.univ \ pair, (g.apply s w).toNat =
      ∑ w ∈ Finset.univ \ pair, (s w).toNat := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, pair] at hw
    rw [ComparatorGate.apply_of_ne g s hw.2.1 hw.2.2]
  have hpair : ∑ w ∈ pair, (g.apply s w).toNat = ∑ w ∈ pair, (s w).toNat := by
    simp only [pair, Finset.sum_pair g.ne, ComparatorGate.apply_first, ComparatorGate.apply_second]
    cases s g.first <;> cases s g.second <;> rfl
  rw [hrest, hpair]

private theorem sum_toNat_evalGates {W : ℕ} (gs : List (ComparatorGate W)) (s : Fin W → Bool) :
    (∑ w : Fin W, (evalGates gs s w).toNat) = ∑ w : Fin W, (s w).toNat := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih => exact (ih (g.apply s)).trans (sum_toNat_apply g s)

private theorem deficit_pair_identity (a₁ b₁ a₂ b₂ : Bool) :
    (if (a₁ && a₂) = true ∧ (b₁ && b₂) = false then 1 else 0) +
      (if (a₁ || a₂) = true ∧ (b₁ || b₂) = false then 1 else 0) +
      ((a₁ && !b₁ && !a₂ && b₂) || (!a₁ && b₁ && a₂ && !b₂)).toNat =
    (if a₁ = true ∧ b₁ = false then 1 else 0) +
      (if a₂ = true ∧ b₂ = false then 1 else 0) := by
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide

private theorem card_diff_apply_add_anti {W : ℕ} (g : ComparatorGate W) (s₁ s₂ : Fin W → Bool) :
    ((Finset.univ.filter fun w => g.apply s₁ w = true ∧ g.apply s₂ w = false).card) +
      ((s₁ g.first && !s₂ g.first && !s₁ g.second && s₂ g.second) ||
        (!s₁ g.first && s₂ g.first && s₁ g.second && !s₂ g.second)).toNat =
    (Finset.univ.filter fun w => s₁ w = true ∧ s₂ w = false).card := by
  rw [Finset.card_filter, Finset.card_filter]
  let pair : Finset (Fin W) := {g.first, g.second}
  rw [← Finset.sum_sdiff (Finset.subset_univ pair),
    ← Finset.sum_sdiff (s₁ := pair) (s₂ := Finset.univ) (Finset.subset_univ pair)]
  have hrest :
      (∑ w ∈ Finset.univ \ pair, if g.apply s₁ w = true ∧ g.apply s₂ w = false then 1 else 0) =
      ∑ w ∈ Finset.univ \ pair, if s₁ w = true ∧ s₂ w = false then 1 else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, pair] at hw
    rw [ComparatorGate.apply_of_ne g s₁ hw.2.1 hw.2.2,
      ComparatorGate.apply_of_ne g s₂ hw.2.1 hw.2.2]
  rw [hrest, add_assoc]
  congr 1
  simp only [pair, Finset.sum_pair g.ne, ComparatorGate.apply_first, ComparatorGate.apply_second]
  exact deficit_pair_identity (s₁ g.first) (s₂ g.first) (s₁ g.second) (s₂ g.second)

private theorem card_diff_evalGates_le {W : ℕ} (gs : List (ComparatorGate W))
    (s₁ s₂ : Fin W → Bool) :
    (Finset.univ.filter fun w => evalGates gs s₁ w = true ∧ evalGates gs s₂ w = false).card ≤
      (Finset.univ.filter fun w => s₁ w = true ∧ s₂ w = false).card := by
  induction gs generalizing s₁ s₂ with
  | nil => exact le_rfl
  | cons g rest ih =>
    have hstep := card_diff_apply_add_anti g s₁ s₂
    exact (ih (g.apply s₁) (g.apply s₂)).trans (by omega)

/-- Hamming conservation, `COPY` impossibility, `(1, 0)`-deficit, and KW routing. -/
theorem conservation_fanout_and_kwRouting :
    (∀ {n : ℕ} (C : ComparatorCircuit n) (x : BitString n),
      (∑ w, (C.evalState x w).toNat) = ∑ w, ((C.init w).eval x).toNat) ∧
    (∀ {W : ℕ} (init : Fin W → WireInit 1), (∀ w, (init w).isMonotone = true) →
      (Finset.univ.filter fun w => init w = .pos 0).card ≤ 1 →
      ∀ (gs : List (ComparatorGate W)) (o₁ o₂ : Fin W), o₁ ≠ o₂ →
        ¬ ∀ x : BitString 1,
          evalGates gs (fun w => (init w).eval x) o₁ = x 0 ∧
          evalGates gs (fun w => (init w).eval x) o₂ = x 0) ∧
    (∀ {W : ℕ} (g : ComparatorGate W) (s₁ s₂ : Fin W → Bool),
      let diff (a b : Fin W → Bool) := Finset.univ.filter fun w => a w = true ∧ b w = false
      let anti := (s₁ g.first && !s₂ g.first && !s₁ g.second && s₂ g.second) ||
                  (!s₁ g.first && s₂ g.first && s₁ g.second && !s₂ g.second)
      (diff (g.apply s₁) (g.apply s₂)).card + anti.toNat = (diff s₁ s₂).card ∧
      ∃ ι : ↥(diff (g.apply s₁) (g.apply s₂)) → ↥(diff s₁ s₂),
        Function.Injective ι ∧
        ∀ u, (u.val ≠ g.first ∧ u.val ≠ g.second → (ι u).val = u.val) ∧
          ((u.val = g.first ∨ u.val = g.second) →
            (ι u).val = g.first ∨ (ι u).val = g.second)) := by
  refine ⟨fun C x => sum_toNat_evalGates C.gates _, ?_, ?_⟩
  · intro W init hmono hpos gs o₁ o₂ hne hcopy
    let x₁ : BitString 1 := fun _ => true
    let x₀ : BitString 1 := fun _ => false
    let s₁ : Fin W → Bool := fun w => (init w).eval x₁
    let s₀ : Fin W → Bool := fun w => (init w).eval x₀
    have hle := card_diff_evalGates_le gs s₁ s₀
    have hinit_sub :
        (Finset.univ.filter fun w => s₁ w = true ∧ s₀ w = false) ⊆
          Finset.univ.filter fun w => init w = .pos 0 := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s₁, s₀, x₁, x₀] at hw ⊢
      cases hw_eq : init w with
      | const b =>
        rw [hw_eq] at hw
        cases b <;> simp [WireInit.eval] at hw
      | pos i => exact congrArg WireInit.pos (Subsingleton.elim i 0)
      | neg i =>
        have hm := hmono w
        simp [hw_eq, WireInit.isMonotone] at hm
    have hinit_le : (Finset.univ.filter fun w => s₁ w = true ∧ s₀ w = false).card ≤ 1 :=
      (Finset.card_le_card hinit_sub).trans hpos
    have hpair_sub : ({o₁, o₂} : Finset (Fin W)) ⊆
        Finset.univ.filter fun w => evalGates gs s₁ w = true ∧ evalGates gs s₀ w = false := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · exact ⟨(hcopy x₁).1, (hcopy x₀).1⟩
      · exact ⟨(hcopy x₁).2, (hcopy x₀).2⟩
    have htwo : 2 ≤ (Finset.univ.filter fun w =>
        evalGates gs s₁ w = true ∧ evalGates gs s₀ w = false).card := by
      calc 2 = ({o₁, o₂} : Finset (Fin W)).card := (Finset.card_pair hne).symm
        _ ≤ _ := Finset.card_le_card hpair_sub
    omega
  · intro W g s₁ s₂ diff anti
    have hid : (diff (g.apply s₁) (g.apply s₂)).card + anti.toNat = (diff s₁ s₂).card :=
      card_diff_apply_add_anti g s₁ s₂
    refine ⟨hid, ?_⟩
    let route (w : Fin W) : Fin W :=
      if w = g.first then
        if s₁ g.first = true ∧ s₂ g.first = false then g.first else g.second
      else if w = g.second then
        if s₁ g.second = true ∧ s₂ g.second = false then g.second else g.first
      else w
    have hmem : ∀ w ∈ diff (g.apply s₁) (g.apply s₂), route w ∈ diff s₁ s₂ := by
      intro w hw
      simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      by_cases h1 : w = g.first
      · subst h1
        rw [ComparatorGate.apply_first, ComparatorGate.apply_first] at hw
        dsimp only [route]
        rw [ite_eq_left rfl]
        split_ifs with hgf
        · exact hgf
        · rcases hw with ⟨ha, hb⟩
          cases h11 : s₁ g.first <;> cases h12 : s₂ g.first <;>
            cases h21 : s₁ g.second <;> cases h22 : s₂ g.second <;> simp_all
      · by_cases h2 : w = g.second
        · subst h2
          rw [ComparatorGate.apply_second, ComparatorGate.apply_second] at hw
          dsimp only [route]
          rw [ite_eq_right h1, ite_eq_left rfl]
          split_ifs with hgs
          · exact hgs
          · rcases hw with ⟨ha, hb⟩
            cases h11 : s₁ g.first <;> cases h12 : s₂ g.first <;>
              cases h21 : s₁ g.second <;> cases h22 : s₂ g.second <;> simp_all
        · rw [ComparatorGate.apply_of_ne g s₁ h1 h2, ComparatorGate.apply_of_ne g s₂ h1 h2] at hw
          simpa [route, h1, h2] using hw
    refine ⟨fun u => ⟨route u.val, hmem u.val u.property⟩, ?_, ?_⟩
    · intro u v huv
      have hrv : route u.val = route v.val := congrArg Subtype.val huv
      have hpair_mem : ∀ w, (w = g.first ∨ w = g.second) →
          route w = g.first ∨ route w = g.second := by
        intro w hw
        dsimp only [route]
        rcases hw with rfl | rfl
        · rw [ite_eq_left rfl]; split_ifs <;> simp
        · rw [ite_eq_right g.ne.symm, ite_eq_left rfl]; split_ifs <;> simp
      apply Subtype.ext
      by_cases hu : u.val = g.first ∨ u.val = g.second
      · by_cases hv : v.val = g.first ∨ v.val = g.second
        · rcases hu with hu1 | hu2 <;> rcases hv with hv1 | hv2
          · exact hu1.trans hv1.symm
          · exfalso
            have hu_d := u.property
            have hv_d := v.property
            rw [hu1] at hu_d hrv
            rw [hv2] at hv_d hrv
            simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and,
              ComparatorGate.apply_first, ComparatorGate.apply_second] at hu_d hv_d
            have hvals : (s₁ g.first = true ∧ s₂ g.first = false) ∧
                (s₁ g.second = true ∧ s₂ g.second = false) := by
              cases h11 : s₁ g.first <;> cases h12 : s₂ g.first <;>
                cases h21 : s₁ g.second <;> cases h22 : s₂ g.second <;> simp_all
            simp only [route, ↓reduceIte, g.ne.symm, hvals.1, hvals.2] at hrv
            exact g.ne hrv
          · exfalso
            have hu_d := u.property
            have hv_d := v.property
            rw [hu2] at hu_d hrv
            rw [hv1] at hv_d hrv
            simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and,
              ComparatorGate.apply_first, ComparatorGate.apply_second] at hu_d hv_d
            have hvals : (s₁ g.first = true ∧ s₂ g.first = false) ∧
                (s₁ g.second = true ∧ s₂ g.second = false) := by
              cases h11 : s₁ g.first <;> cases h12 : s₂ g.first <;>
                cases h21 : s₁ g.second <;> cases h22 : s₂ g.second <;> simp_all
            simp only [route, ↓reduceIte, g.ne.symm, hvals.1, hvals.2] at hrv
            exact g.ne hrv.symm
          · exact hu2.trans hv2.symm
        · exfalso
          push Not at hv
          have hr_v : route v.val = v.val := by simp [route, hv.1, hv.2]
          rw [hr_v] at hrv
          rcases hpair_mem u.val hu with hgf | hgs
          · exact hv.1 (hrv.symm.trans hgf)
          · exact hv.2 (hrv.symm.trans hgs)
      · push Not at hu
        have hr_u : route u.val = u.val := by simp [route, hu.1, hu.2]
        by_cases hv : v.val = g.first ∨ v.val = g.second
        · exfalso
          rw [hr_u] at hrv
          rcases hpair_mem v.val hv with hgf | hgs
          · exact hu.1 (hrv.trans hgf)
          · exact hu.2 (hrv.trans hgs)
        · push Not at hv
          have hr_v : route v.val = v.val := by simp [route, hv.1, hv.2]
          exact hr_u.symm.trans (hrv.trans hr_v)
    · intro u
      refine ⟨fun ⟨h1, h2⟩ => by simp [route, h1, h2], fun h => ?_⟩
      dsimp only [route]
      rcases h with h1 | h2
      · rw [ite_eq_left h1]; split_ifs <;> simp
      · rw [h2, ite_eq_right g.ne.symm, ite_eq_left rfl]; split_ifs <;> simp

/-! ### Semifilter pair-cover and universal submodular wire fusion -/

private def applyWireSet {U : Type*} {W : ℕ} (g : ComparatorGate W)
    (S : Fin W → Set U) : Fin W → Set U :=
  fun w => if w = g.first then S g.first ∩ S g.second
    else if w = g.second then S g.first ∪ S g.second else S w

private def evalWireSets {U : Type*} {W : ℕ} :
    List (ComparatorGate W) → (Fin W → Set U) → (Fin W → Set U)
  | [], S => S
  | g :: gs, S => evalWireSets gs (applyWireSet g S)

private def gatePairList {U V : Type*} {W : ℕ} (f : V → U) :
    List (ComparatorGate W) → (Fin W → Set U) → List (Set V × Set V)
  | [], _ => []
  | g :: gs, S => (f ⁻¹' S g.first, f ⁻¹' S g.second) :: gatePairList f gs (applyWireSet g S)

private theorem length_gatePairList {U V : Type*} {W : ℕ} (f : V → U)
    (gs : List (ComparatorGate W)) (S : Fin W → Set U) :
    (gatePairList f gs S).length = gs.length := by
  induction gs generalizing S with
  | nil => rfl
  | cons g rest ih => simp [gatePairList, ih]

private theorem mem_evalWireSets_iff {U : Type*} {W : ℕ} (gs : List (ComparatorGate W))
    {S : Fin W → Set U} {s : Fin W → Bool} (x : U) (hS : ∀ w, x ∈ S w ↔ s w = true) :
    ∀ w, x ∈ evalWireSets gs S w ↔ evalGates gs s w = true := by
  induction gs generalizing S s with
  | nil => exact hS
  | cons g rest ih =>
    refine ih (fun w => ?_)
    by_cases h1 : w = g.first
    · subst h1
      simp only [applyWireSet, ↓reduceIte, Set.mem_inter_iff, hS,
        ComparatorGate.apply_first, Bool.and_eq_true]
    · by_cases h2 : w = g.second
      · subst h2
        simp only [applyWireSet, g.ne.symm, ↓reduceIte, Set.mem_union, hS,
          ComparatorGate.apply_second, Bool.or_eq_true]
      · simp only [applyWireSet, h1, h2, ↓reduceIte, hS, ComparatorGate.apply_of_ne g s h1 h2]

private theorem preserves_evalWireSets {U : Type*} {n W : ℕ} {target : Set U}
    {input : Fin n → Set U} {admissible : Fusion.Semifilter ↥(targetᶜ) → Prop}
    (wt : Fusion.SemifilterWitness target input admissible) :
    ∀ (gs : List (ComparatorGate W)) (S : Fin W → Set U),
      (∀ w, wt.predicate (S w)) →
      (∀ p ∈ gatePairList Subtype.val gs S, wt.filter.PreservesPair p) →
      ∀ w, wt.predicate (evalWireSets gs S w)
  | [], S, hS, _, w => hS w
  | g :: gs, S, hS, hp, w => by
    have hp_head : wt.filter.PreservesPair
        (Subtype.val ⁻¹' S g.first, Subtype.val ⁻¹' S g.second) :=
      hp _ (List.mem_cons_self)
    have hnext : ∀ u, wt.predicate (applyWireSet g S u) := by
      intro u hx
      by_cases h1 : u = g.first
      · subst h1
        simp only [applyWireSet, ↓reduceIte, Set.mem_inter_iff] at hx
        simp only [applyWireSet, ↓reduceIte]
        exact hp_head (hS g.first hx.1) (hS g.second hx.2)
      · by_cases h2 : u = g.second
        · subst h2
          simp only [applyWireSet, g.ne.symm, ↓reduceIte, Set.mem_union] at hx
          simp only [applyWireSet, g.ne.symm, ↓reduceIte]
          rcases hx with hx1 | hx2
          · exact wt.filter.monotone (fun _ hy => Or.inl hy) (hS g.first hx1)
          · exact wt.filter.monotone (fun _ hy => Or.inr hy) (hS g.second hx2)
        · simp only [applyWireSet, h1, h2, ↓reduceIte] at hx ⊢
          exact hS u hx
    exact preserves_evalWireSets wt gs (applyWireSet g S) hnext
      (fun p hmem => hp p (List.mem_cons_of_mem _ hmem)) w

/-- Semifilter `pairCoverComplexity` upper bound `≤ C.size` on monotone comparator circuits. -/
theorem ComparatorCircuit.pairCoverComplexity_le_size {n : ℕ} (C : ComparatorCircuit n)
    (hC : C.IsMonotone)
    (admissible : Fusion.Semifilter ↥({x : BitString n | C.eval x = true}ᶜ) → Prop :=
      fun _ => True) :
    Fusion.pairCoverComplexity {x | C.eval x = true} (fun i => {x | x i = true}) admissible ≤
      C.size := by
  let target : Set (BitString n) := {x | C.eval x = true}
  let input : Fin n → Set (BitString n) := fun i => {x | x i = true}
  let S₀ : Fin C.wires → Set (BitString n) := fun w => {x | (C.init w).eval x = true}
  have hout_eq : evalWireSets C.gates S₀ C.out = target := by
    ext x
    exact mem_evalWireSets_iff C.gates x (fun _ => Iff.rfl) C.out
  let cover : Fusion.PairCover target input admissible :=
    { pairs := gatePairList Subtype.val C.gates S₀
      isCover := fun wt hp => by
        have hinit : ∀ w, wt.predicate (S₀ w) := by
          intro w hx
          cases hw : C.init w with
          | const b =>
            cases b
            · simp [S₀, hw, WireInit.eval] at hx
            · exact wt.filter.monotone (fun _ _ => by simp [S₀, hw, WireInit.eval])
                wt.filter.apply_univ
          | pos i =>
            have hxi : wt.point.val ∈ input i := by simpa [S₀, hw, WireInit.eval, input] using hx
            have hsub : S₀ w = input i := by
              ext y; simp [S₀, hw, WireInit.eval, input]
            rw [hsub]
            exact wt.above i hxi
          | neg i =>
            have hm := hC w
            simp [hw, WireInit.isMonotone] at hm
        have hend := preserves_evalWireSets wt C.gates S₀ hinit hp C.out
        rw [hout_eq] at hend
        exact wt.not_predicate_target hend }
  have hlen : cover.pairs.length = C.size := length_gatePairList Subtype.val C.gates S₀
  rw [← hlen]
  exact Fusion.pairCoverComplexity_le cover

private theorem sum_submodular_evalGates_le {α : Type*} {W : ℕ}
    (μ : (α → Bool) → ℕ)
    (hsub : ∀ f h : α → Bool, μ (fun a => f a && h a) + μ (fun a => f a || h a) ≤ μ f + μ h)
    (gs : List (ComparatorGate W)) (S : Finset (Fin W)) (σ : Fin W → α → Bool) :
    ∑ w ∈ S, μ (fun a => evalGates gs (fun u => σ u a) w) ≤
      ∑ w ∈ ComparatorCircuit.activeWiresAux gs S, μ (σ w) := by
  induction gs generalizing σ with
  | nil => rfl
  | cons g rest ih =>
    let σ' : Fin W → α → Bool := fun w a => g.apply (fun u => σ u a) w
    have hstep := ih σ'
    dsimp only [ComparatorCircuit.activeWiresAux, evalGates]
    set S' := ComparatorCircuit.activeWiresAux rest S
    split_ifs with hact
    · set T := insert g.first (insert g.second S')
      have hsub_ST : S' ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
      have hle1 : ∑ w ∈ S', μ (σ' w) ≤ ∑ w ∈ T, μ (σ' w) :=
        Finset.sum_le_sum_of_subset hsub_ST
      let pair : Finset (Fin W) := {g.first, g.second}
      have hpair_sub : pair ⊆ T := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, pair] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hle2 : ∑ w ∈ T, μ (σ' w) ≤ ∑ w ∈ T, μ (σ w) := by
        rw [← Finset.sum_sdiff hpair_sub, ← Finset.sum_sdiff (s₁ := pair) (s₂ := T) hpair_sub]
        have hrest : ∑ w ∈ T \ pair, μ (σ' w) = ∑ w ∈ T \ pair, μ (σ w) := by
          refine Finset.sum_congr rfl fun w hw => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, pair] at hw
          have hfn : σ' w = σ w := by
            funext a
            exact ComparatorGate.apply_of_ne g _ hw.2.1 hw.2.2
          rw [hfn]
        have hpair : ∑ w ∈ pair, μ (σ' w) ≤ ∑ w ∈ pair, μ (σ w) := by
          simp only [pair, Finset.sum_pair g.ne]
          have hf1 : σ' g.first = fun a => σ g.first a && σ g.second a := by
            funext a; exact ComparatorGate.apply_first g _
          have hf2 : σ' g.second = fun a => σ g.first a || σ g.second a := by
            funext a; exact ComparatorGate.apply_second g _
          rw [hf1, hf2]
          exact hsub (σ g.first) (σ g.second)
        exact Nat.add_le_add (le_of_eq hrest) hpair
      exact hstep.trans (hle1.trans hle2)
    · have heq : ∑ w ∈ S', μ (σ' w) = ∑ w ∈ S', μ (σ w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have h1 : w ≠ g.first := fun hh => hact (Or.inl (hh ▸ hw))
        have h2 : w ≠ g.second := fun hh => hact (Or.inr (hh ▸ hw))
        have hfn : σ' w = σ w := by
          funext a
          exact ComparatorGate.apply_of_ne g _ h1 h2
        rw [hfn]
      exact hstep.trans_eq heq

/-- Universal submodular wire fusion on comparator circuits. -/
theorem ComparatorCircuit.submodular_le_sum_activeCounts {α : Type*} {n : ℕ}
    (μ : (α → Bool) → ℕ) (hfalse : μ (fun _ => false) = 0) (htrue : μ (fun _ => true) = 0)
    (hsub : ∀ f h : α → Bool, μ (fun a => f a && h a) + μ (fun a => f a || h a) ≤ μ f + μ h)
    (C : ComparatorCircuit n) (π : α → BitString n) :
    μ (fun a => C.eval (π a)) ≤ ∑ i : Fin n,
      (C.activePosCount i * μ (fun a => π a i) + C.activeNegCount i * μ (fun a => !(π a i))) := by
  have hmain := sum_submodular_evalGates_le μ hsub C.gates {C.out}
    (fun w a => (C.init w).eval (π a))
  simp only [Finset.sum_singleton] at hmain
  refine hmain.trans_eq ?_
  have hpoint (w : Fin C.wires) :
      μ (fun a => (C.init w).eval (π a)) =
        ∑ i : Fin n, ((if C.init w = .pos i then μ (fun a => π a i) else 0) +
          (if C.init w = .neg i then μ (fun a => !(π a i)) else 0)) := by
    rw [Finset.sum_add_distrib]
    cases hw : C.init w with
    | const b =>
      cases b
      · simp [WireInit.eval, hfalse]
      · simp [WireInit.eval, htrue]
    | pos i => simp [WireInit.eval]
    | neg i => simp [WireInit.eval]
  calc ∑ w ∈ C.activeWires, μ (fun a => (C.init w).eval (π a))
      = ∑ w ∈ C.activeWires, ∑ i : Fin n,
          ((if C.init w = .pos i then μ (fun a => π a i) else 0) +
           (if C.init w = .neg i then μ (fun a => !(π a i)) else 0)) :=
        Finset.sum_congr rfl fun w _ => hpoint w
    _ = ∑ i : Fin n, ∑ w ∈ C.activeWires,
          ((if C.init w = .pos i then μ (fun a => π a i) else 0) +
           (if C.init w = .neg i then μ (fun a => !(π a i)) else 0)) :=
        Finset.sum_comm
    _ = ∑ i : Fin n,
          (C.activePosCount i * μ (fun a => π a i) +
           C.activeNegCount i * μ (fun a => !(π a i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        rfl

/-- All-field two-sided and monotone comparator witness-rank bounds. -/
theorem ComparatorCircuit.rank_le_sum_active_witnessSlices {F U V : Type*} [Field F]
    [Finite U] [Finite V] {n : ℕ} (C : ComparatorCircuit n)
    (x : U → Finset (Fin n)) (y : V → Finset (Fin n))
    (hx : ∀ u, C.eval (fun i => decide (i ∈ x u)) = true)
    (hy : ∀ v, C.eval (fun i => decide (i ∈ y v)) = false) (A : Matrix U V F) :
    A.rank ≤ ∑ i : Fin n,
      (C.activePosCount i * (MonotoneSpanProgram.posWitnessSlice x y A i).rank +
       C.activeNegCount i * (MonotoneSpanProgram.negWitnessSlice x y A i).rank) ∧
    (C.IsMonotone → A.rank ≤ ∑ i : Fin n,
      C.activePosCount i * (MonotoneSpanProgram.posWitnessSlice x y A i).rank) := by
  let μ (g : Finset (Fin n) → Bool) : ℕ := (MonotoneSpanProgram.witnessMatrix x y A g).rank
  have h0 : μ (fun _ => false) = 0 := by
    have hz : MonotoneSpanProgram.witnessMatrix x y A (fun _ => false) = 0 := by
      ext u v; simp [MonotoneSpanProgram.witnessMatrix]
    simp [μ, hz]
  have h1 : μ (fun _ => true) = 0 := by
    have hz : MonotoneSpanProgram.witnessMatrix x y A (fun _ => true) = 0 := by
      ext u v; simp [MonotoneSpanProgram.witnessMatrix]
    simp [μ, hz]
  have hsub : ∀ f h : Finset (Fin n) → Bool,
      μ (fun s => f s && h s) + μ (fun s => f s || h s) ≤ μ f + μ h := by
    intro f h
    rw [Nat.add_comm]
    exact MonotoneSpanProgram.rank_witnessMatrix_submodular x y A f h
  let π (s : Finset (Fin n)) : BitString n := fun i => decide (i ∈ s)
  have hwf : MonotoneSpanProgram.witnessMatrix x y A (fun s => C.eval (π s)) = A := by
    ext u v
    simp [MonotoneSpanProgram.witnessMatrix, π, hx u, hy v]
  have htwo : A.rank ≤ ∑ i : Fin n,
      (C.activePosCount i * (MonotoneSpanProgram.posWitnessSlice x y A i).rank +
       C.activeNegCount i * (MonotoneSpanProgram.negWitnessSlice x y A i).rank) := by
    have hb := C.submodular_le_sum_activeCounts μ h0 h1 hsub π
    simpa only [μ, hwf, π, MonotoneSpanProgram.posWitnessSlice,
      MonotoneSpanProgram.negWitnessSlice] using hb
  refine ⟨htwo, fun hC => htwo.trans_eq ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  have hneg0 : C.activeNegCount i = 0 := by
    rw [ComparatorCircuit.activeNegCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hwn
    have hm := hC w
    simp [hwn, WireInit.isMonotone] at hm
  simp [hneg0]

/-! ### Formula compilers and class inclusions -/

private def liftGateLeft {W₁ : ℕ} (W₂ : ℕ) (g : ComparatorGate W₁) : ComparatorGate (W₁ + W₂) where
  first := Fin.castAdd W₂ g.first
  second := Fin.castAdd W₂ g.second
  ne := fun h => g.ne ((Fin.castAdd_injective W₁ W₂) h)

private def liftGateRight (W₁ : ℕ) {W₂ : ℕ} (g : ComparatorGate W₂) : ComparatorGate (W₁ + W₂) where
  first := Fin.natAdd W₁ g.first
  second := Fin.natAdd W₁ g.second
  ne := fun h => g.ne ((Fin.natAdd_injective W₂ W₁) h)

private theorem evalGates_liftGateLeft {W₁ W₂ : ℕ} (gs : List (ComparatorGate W₁))
    (s₁ : Fin W₁ → Bool) (s₂ : Fin W₂ → Bool) :
    evalGates (gs.map (liftGateLeft W₂)) (Fin.append s₁ s₂) =
      Fin.append (evalGates gs s₁) s₂ := by
  induction gs generalizing s₁ with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, evalGates]
    have hap : (liftGateLeft W₂ g).apply (Fin.append s₁ s₂) = Fin.append (g.apply s₁) s₂ := by
      funext w
      cases w using Fin.addCases with
      | left u =>
        have h1 : (Fin.castAdd W₂ u = Fin.castAdd W₂ g.first) ↔ (u = g.first) :=
          (Fin.castAdd_injective W₁ W₂).eq_iff
        have h2 : (Fin.castAdd W₂ u = Fin.castAdd W₂ g.second) ↔ (u = g.second) :=
          (Fin.castAdd_injective W₁ W₂).eq_iff
        simp [ComparatorGate.apply, liftGateLeft, h1, h2]
      | right v =>
        have h1 : Fin.natAdd W₁ v ≠ Fin.castAdd W₂ g.first := by simp [Fin.ext_iff]; omega
        have h2 : Fin.natAdd W₁ v ≠ Fin.castAdd W₂ g.second := by simp [Fin.ext_iff]; omega
        simp [ComparatorGate.apply, liftGateLeft, h1, h2]
    rw [hap, ih]

private theorem evalGates_liftGateRight {W₁ W₂ : ℕ} (gs : List (ComparatorGate W₂))
    (s₁ : Fin W₁ → Bool) (s₂ : Fin W₂ → Bool) :
    evalGates (gs.map (liftGateRight W₁)) (Fin.append s₁ s₂) =
      Fin.append s₁ (evalGates gs s₂) := by
  induction gs generalizing s₂ with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, evalGates]
    have hap : (liftGateRight W₁ g).apply (Fin.append s₁ s₂) = Fin.append s₁ (g.apply s₂) := by
      funext w
      cases w using Fin.addCases with
      | left u =>
        have h1 : Fin.castAdd W₂ u ≠ Fin.natAdd W₁ g.first := by simp [Fin.ext_iff]; omega
        have h2 : Fin.castAdd W₂ u ≠ Fin.natAdd W₁ g.second := by simp [Fin.ext_iff]; omega
        simp [ComparatorGate.apply, liftGateRight, h1, h2]
      | right v =>
        have h1 : (Fin.natAdd W₁ v = Fin.natAdd W₁ g.first) ↔ (v = g.first) :=
          (Fin.natAdd_injective W₂ W₁).eq_iff
        have h2 : (Fin.natAdd W₁ v = Fin.natAdd W₁ g.second) ↔ (v = g.second) :=
          (Fin.natAdd_injective W₂ W₁).eq_iff
        simp [ComparatorGate.apply, liftGateRight, h1, h2]
    rw [hap, ih]

private def combineCircuits {n : ℕ} (pickMax : Bool) (C₀ C₁ : ComparatorCircuit n) :
    ComparatorCircuit n :=
  let o₀ : Fin (C₀.wires + C₁.wires) := Fin.castAdd C₁.wires C₀.out
  let o₁ : Fin (C₀.wires + C₁.wires) := Fin.natAdd C₀.wires C₁.out
  have hne : o₀ ≠ o₁ := by simp [o₀, o₁, Fin.ext_iff]; omega
  { wires := C₀.wires + C₁.wires
    init := Fin.append C₀.init C₁.init
    gates := C₀.gates.map (liftGateLeft C₁.wires) ++ C₁.gates.map (liftGateRight C₀.wires) ++
      [⟨o₀, o₁, hne⟩]
    out := if pickMax then o₁ else o₀ }

private theorem combineCircuits_spec {n : ℕ} (pickMax : Bool) (C₀ C₁ : ComparatorCircuit n) :
    (∀ x, (combineCircuits pickMax C₀ C₁).eval x =
      (if pickMax then C₀.eval x || C₁.eval x else C₀.eval x && C₁.eval x)) ∧
    (combineCircuits pickMax C₀ C₁).inputWireCount = C₀.inputWireCount + C₁.inputWireCount ∧
    (combineCircuits pickMax C₀ C₁).size = C₀.size + C₁.size + 1 ∧
    (combineCircuits pickMax C₀ C₁).wires = C₀.wires + C₁.wires ∧
    (C₀.IsMonotone → C₁.IsMonotone → (combineCircuits pickMax C₀ C₁).IsMonotone) := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · intro x
    have hinit : (fun w => ((Fin.append C₀.init C₁.init w)).eval x) =
        Fin.append (fun w => (C₀.init w).eval x) (fun w => (C₁.init w).eval x) := by
      funext w
      cases w using Fin.addCases <;> simp
    dsimp only [ComparatorCircuit.eval, ComparatorCircuit.evalState, combineCircuits]
    rw [hinit, evalGates_append, evalGates_append, evalGates_liftGateLeft, evalGates_liftGateRight]
    dsimp only [evalGates]
    let gComb : ComparatorGate (C₀.wires + C₁.wires) :=
      ⟨Fin.castAdd C₁.wires C₀.out, Fin.natAdd C₀.wires C₁.out, by simp [Fin.ext_iff]; omega⟩
    cases pickMax
    · change gComb.apply _ gComb.first = _
      rw [ComparatorGate.apply_first, Fin.append_left, Fin.append_right]
      rfl
    · change gComb.apply _ gComb.second = _
      rw [ComparatorGate.apply_second, Fin.append_left, Fin.append_right]
      rfl
  · dsimp only [ComparatorCircuit.inputWireCount, combineCircuits]
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  · simp only [ComparatorCircuit.size, combineCircuits, List.length_append, List.length_map,
      List.length_singleton]
  · intro h0 h1 w
    cases w using Fin.addCases with
    | left u => simpa [combineCircuits] using h0 u
    | right v => simpa [combineCircuits] using h1 v

private def compileBoolFormula {n : ℕ} (pol : Bool) :
    Formula Boolean.signature n → ComparatorCircuit n
  | .input i =>
    { wires := 1, init := fun _ => if pol then .pos i else .neg i, gates := [], out := 0 }
  | .gate (.const b) _ =>
    { wires := 1, init := fun _ => .const (if pol then b else !b), gates := [], out := 0 }
  | .gate .not args => compileBoolFormula (!pol) (args 0)
  | .gate .and args =>
    combineCircuits (!pol) (compileBoolFormula pol (args 0)) (compileBoolFormula pol (args 1))
  | .gate .or args =>
    combineCircuits pol (compileBoolFormula pol (args 0)) (compileBoolFormula pol (args 1))

private theorem compileBoolFormula_spec {n : ℕ} (F : Formula Boolean.signature n) (pol : Bool) :
    (∀ x, (compileBoolFormula pol F).eval x = (if pol then F.eval Boolean.interpretation x
        else !(F.eval Boolean.interpretation x))) ∧
      (compileBoolFormula pol F).inputWireCount = F.leafSize ∧
      (compileBoolFormula pol F).size = F.cost Boolean.binaryCost ∧
      (compileBoolFormula pol F).wires ≤ F.size + 1 := by
  induction F generalizing pol with
  | input i =>
    refine ⟨fun x => ?_, ?_, rfl, le_rfl⟩
    · cases pol <;> rfl
    · dsimp only [compileBoolFormula, ComparatorCircuit.inputWireCount]
      rw [Finset.card_filter, Fin.sum_univ_one]
      cases pol <;> rfl
  | gate op args ih =>
    cases op with
    | const b =>
      refine ⟨fun x => by cases pol <;> rfl, ?_, rfl, by simp [compileBoolFormula]⟩
      dsimp only [compileBoolFormula, ComparatorCircuit.inputWireCount]
      rw [Finset.card_filter, Fin.sum_univ_one]
      cases pol <;> cases b <;> rfl
    | not =>
      obtain ⟨he, hleaf, hcost, hw⟩ := ih 0 (!pol)
      refine ⟨fun x => ?_, ?_, ?_, ?_⟩
      · simp only [compileBoolFormula, he, Formula.eval_gate, Boolean.interpretation]
        cases pol <;> simp
      · simpa [compileBoolFormula, Formula.leafSize_gate, Fin.sum_univ_one] using hleaf
      · have hb0 : Boolean.binaryCost .not = 0 := rfl
        simpa [compileBoolFormula, Formula.cost_gate, Fin.sum_univ_one, hb0] using hcost
      · simp only [compileBoolFormula, Formula.size_gate, Fin.sum_univ_one]
        omega
    | and =>
      obtain ⟨he0, hl0, hc0, hw0⟩ := ih 0 pol
      obtain ⟨he1, hl1, hc1, hw1⟩ := ih 1 pol
      obtain ⟨hce, hcl, hcs, hcw, -⟩ :=
        combineCircuits_spec (!pol) (compileBoolFormula pol (args 0))
          (compileBoolFormula pol (args 1))
      refine ⟨fun x => ?_, ?_, ?_, ?_⟩
      · simp only [compileBoolFormula, hce, he0, he1, Formula.eval_gate, Boolean.interpretation]
        cases pol <;> cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl
      · simp only [compileBoolFormula, hcl, hl0, hl1, Formula.leafSize_gate, Fin.sum_univ_two]
      · have hb1 : Boolean.binaryCost .and = 1 := rfl
        simp only [compileBoolFormula, hcs, hc0, hc1, Formula.cost_gate, Fin.sum_univ_two, hb1]
      · simp only [compileBoolFormula, hcw, Formula.size_gate, Fin.sum_univ_two]
        omega
    | or =>
      obtain ⟨he0, hl0, hc0, hw0⟩ := ih 0 pol
      obtain ⟨he1, hl1, hc1, hw1⟩ := ih 1 pol
      obtain ⟨hce, hcl, hcs, hcw, -⟩ :=
        combineCircuits_spec pol (compileBoolFormula pol (args 0))
          (compileBoolFormula pol (args 1))
      refine ⟨fun x => ?_, ?_, ?_, ?_⟩
      · simp only [compileBoolFormula, hce, he0, he1, Formula.eval_gate, Boolean.interpretation]
        cases pol <;> cases (args 0).eval Boolean.interpretation x <;>
          cases (args 1).eval Boolean.interpretation x <;> rfl
      · simp only [compileBoolFormula, hcl, hl0, hl1, Formula.leafSize_gate, Fin.sum_univ_two]
      · have hb1 : Boolean.binaryCost .or = 1 := rfl
        simp only [compileBoolFormula, hcs, hc0, hc1, Formula.cost_gate, Fin.sum_univ_two, hb1]
      · simp only [compileBoolFormula, hcw, Formula.size_gate, Fin.sum_univ_two]
        omega

private def compileMonotoneFormula {n : ℕ} : Formula Monotone.signature n → ComparatorCircuit n
  | .input i => { wires := 1, init := fun _ => .pos i, gates := [], out := 0 }
  | .gate (.const b) _ => { wires := 1, init := fun _ => .const b, gates := [], out := 0 }
  | .gate .and args =>
    combineCircuits false (compileMonotoneFormula (args 0)) (compileMonotoneFormula (args 1))
  | .gate .or args =>
    combineCircuits true (compileMonotoneFormula (args 0)) (compileMonotoneFormula (args 1))

private theorem compileMonotoneFormula_spec {n : ℕ} (F : Formula Monotone.signature n) :
    (compileMonotoneFormula F).IsMonotone ∧
      (compileMonotoneFormula F).Computes (F.eval Monotone.interpretation) ∧
      (compileMonotoneFormula F).inputWireCount = F.leafSize ∧
      (compileMonotoneFormula F).size ≤ F.size ∧
      (compileMonotoneFormula F).wires ≤ F.size + 1 := by
  induction F with
  | input i =>
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, le_rfl, le_rfl⟩
    dsimp only [compileMonotoneFormula, ComparatorCircuit.inputWireCount]
    rw [Finset.card_filter, Fin.sum_univ_one]
    rfl
  | gate op args ih =>
    cases op with
    | const b =>
      refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
      · dsimp only [compileMonotoneFormula, ComparatorCircuit.inputWireCount]
        rw [Finset.card_filter, Fin.sum_univ_one]
        rfl
      · simp [compileMonotoneFormula, ComparatorCircuit.size, Formula.size_gate]
      · simp [compileMonotoneFormula, Formula.size_gate]
    | and =>
      obtain ⟨hm0, he0, hl0, hs0, hw0⟩ := ih 0
      obtain ⟨hm1, he1, hl1, hs1, hw1⟩ := ih 1
      obtain ⟨hce, hcl, hcs, hcw, hcm⟩ :=
        combineCircuits_spec false (compileMonotoneFormula (args 0))
          (compileMonotoneFormula (args 1))
      refine ⟨hcm hm0 hm1, fun x => ?_, ?_, ?_, ?_⟩
      · simp only [compileMonotoneFormula, hce, Bool.false_eq_true, ↓reduceIte, he0 x, he1 x]
        rfl
      · simp only [compileMonotoneFormula, hcl, hl0, hl1, Formula.leafSize_gate, Fin.sum_univ_two]
      · simp only [compileMonotoneFormula, hcs, Formula.size_gate, Fin.sum_univ_two]
        omega
      · simp only [compileMonotoneFormula, hcw, Formula.size_gate, Fin.sum_univ_two]
        omega
    | or =>
      obtain ⟨hm0, he0, hl0, hs0, hw0⟩ := ih 0
      obtain ⟨hm1, he1, hl1, hs1, hw1⟩ := ih 1
      obtain ⟨hce, hcl, hcs, hcw, hcm⟩ :=
        combineCircuits_spec true (compileMonotoneFormula (args 0))
          (compileMonotoneFormula (args 1))
      refine ⟨hcm hm0 hm1, fun x => ?_, ?_, ?_, ?_⟩
      · simp only [compileMonotoneFormula, hce, ↓reduceIte, he0 x, he1 x]
        rfl
      · simp only [compileMonotoneFormula, hcl, hl0, hl1, Formula.leafSize_gate, Fin.sum_univ_two]
      · simp only [compileMonotoneFormula, hcs, Formula.size_gate, Fin.sum_univ_two]
        omega
      · simp only [compileMonotoneFormula, hcw, Formula.size_gate, Fin.sum_univ_two]
        omega

private def compGateToCircuit {σ : Signature} (andOp orOp : σ.Op)
    (hAnd : σ.Arity andOp = 2) (hOr : σ.Arity orOp = 2)
    {W : ℕ} (g : ComparatorGate W) : Circuit σ W W :=
  Circuit.pi fun w =>
    if w = g.first then Circuit.oneGate andOp (fun j => ![g.first, g.second] (Fin.cast hAnd j))
    else if w = g.second then Circuit.oneGate orOp (fun j => ![g.first, g.second] (Fin.cast hOr j))
    else Circuit.wiring σ fun _ => w

private def compGatesToCircuit {σ : Signature} (andOp orOp : σ.Op)
    (hAnd : σ.Arity andOp = 2) (hOr : σ.Arity orOp = 2)
    {W : ℕ} : List (ComparatorGate W) → Circuit σ W W
  | [] => Circuit.wiring σ id
  | g :: gs => (compGatesToCircuit andOp orOp hAnd hOr gs).comp
      (compGateToCircuit andOp orOp hAnd hOr g)

private theorem eval_compGatesToCircuit {σ : Signature}
    (I : (o : σ.Op) → (Fin (σ.Arity o) → Bool) → Bool)
    (andOp orOp : σ.Op) (hAnd : σ.Arity andOp = 2) (hOr : σ.Arity orOp = 2)
    (hIAnd : ∀ a b, I andOp (fun j => ![a, b] (Fin.cast hAnd j)) = (a && b))
    (hIOr : ∀ a b, I orOp (fun j => ![a, b] (Fin.cast hOr j)) = (a || b))
    {W : ℕ} (gs : List (ComparatorGate W)) (s : Fin W → Bool) :
    (compGatesToCircuit andOp orOp hAnd hOr gs).eval I s = evalGates gs s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
    simp only [compGatesToCircuit, Circuit.eval_comp]
    have hg : (compGateToCircuit andOp orOp hAnd hOr g).eval I s = g.apply s := by
      funext w
      simp only [compGateToCircuit, Circuit.eval_pi]
      have hmap : ∀ k : Fin 2, s (![g.first, g.second] k) = ![s g.first, s g.second] k :=
        fun k => by fin_cases k <;> rfl
      by_cases h1 : w = g.first
      · subst h1
        simp only [↓reduceIte, Circuit.eval_oneGate, ComparatorGate.apply_first, hmap]
        exact hIAnd (s g.first) (s g.second)
      · by_cases h2 : w = g.second
        · subst h2
          simp only [h1, ↓reduceIte, Circuit.eval_oneGate, ComparatorGate.apply_second, hmap]
          exact hIOr (s g.first) (s g.second)
        · simp only [h1, h2, ↓reduceIte, Circuit.eval_wiring, ComparatorGate.apply_of_ne g s h1 h2]
          rfl
    rw [hg, ih]
    rfl

private theorem size_compGatesToCircuit_le {σ : Signature} (andOp orOp : σ.Op)
    (hAnd : σ.Arity andOp = 2) (hOr : σ.Arity orOp = 2)
    {W : ℕ} (gs : List (ComparatorGate W)) :
    (compGatesToCircuit andOp orOp hAnd hOr gs).size ≤ gs.length * W := by
  induction gs with
  | nil => simp [compGatesToCircuit]
  | cons g rest ih =>
    simp only [compGatesToCircuit, Circuit.size_comp, List.length_cons]
    have hg : (compGateToCircuit andOp orOp hAnd hOr g).size ≤ W := by
      rw [compGateToCircuit, Circuit.size_pi]
      calc ∑ w : Fin W, _ ≤ ∑ _w : Fin W, 1 := by
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs <;> simp
        _ = W := by simp
    nlinarith

private theorem size_pi_le_of_le_one {σ : Signature} {n W : ℕ}
    (f : Fin W → Circuit σ n 1) (hf : ∀ w, (f w).size ≤ 1) :
    (Circuit.pi f).size ≤ W := by
  rw [Circuit.size_pi]
  exact (Finset.sum_le_sum fun w _ => hf w).trans_eq (by simp)

private def boolInitCircuit {n : ℕ} (C : ComparatorCircuit n) :
    Circuit Boolean.signature n C.wires :=
  Circuit.pi fun w => match C.init w with
    | .const b => Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
    | .pos i => Circuit.wiring Boolean.signature fun _ => i
    | .neg i => Circuit.oneGate (σ := Boolean.signature) .not (fun _ => i)

private def comparatorToBoolCircuit {n : ℕ} (C : ComparatorCircuit n) :
    Circuit Boolean.signature n 1 :=
  (Circuit.wiring Boolean.signature fun _ => C.out).comp
    ((compGatesToCircuit (σ := Boolean.signature) .and .or rfl rfl C.gates).comp
      (boolInitCircuit C))

private theorem comparatorToBoolCircuit_spec {n : ℕ} (C : ComparatorCircuit n) :
    (comparatorToBoolCircuit C).Computes Boolean.interpretation (single C.eval) ∧
      (comparatorToBoolCircuit C).size ≤ C.wires + C.size * C.wires := by
  refine ⟨fun x => ?_, ?_⟩
  · funext j
    fin_cases j
    simp only [comparatorToBoolCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      single, Function.comp_apply]
    rw [eval_compGatesToCircuit Boolean.interpretation .and .or rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl)]
    have hinit : (boolInitCircuit C).eval Boolean.interpretation x =
        fun w => (C.init w).eval x := by
      funext w
      simp only [boolInitCircuit, Circuit.eval_pi]
      cases C.init w <;> rfl
    rw [hinit]
    rfl
  · simp only [comparatorToBoolCircuit, Circuit.size_comp]
    have hw0 : (Circuit.wiring Boolean.signature fun _ : Fin 1 => C.out).size = 0 := rfl
    have hinit : (boolInitCircuit C).size ≤ C.wires :=
      size_pi_le_of_le_one _ fun w => by cases C.init w <;> simp
    have hgs := size_compGatesToCircuit_le (σ := Boolean.signature) .and .or rfl rfl C.gates
    rw [hw0]
    dsimp only [ComparatorCircuit.size]
    omega

private def monInitCircuit {n : ℕ} (C : ComparatorCircuit n) :
    Circuit Monotone.signature n C.wires :=
  Circuit.pi fun w => match C.init w with
    | .const b => Circuit.oneGate (σ := Monotone.signature) (.const b) Fin.elim0
    | .pos i => Circuit.wiring Monotone.signature fun _ => i
    | .neg _ => Circuit.oneGate (σ := Monotone.signature) (.const false) Fin.elim0

private def comparatorToMonCircuit {n : ℕ} (C : ComparatorCircuit n) :
    Circuit Monotone.signature n 1 :=
  (Circuit.wiring Monotone.signature fun _ => C.out).comp
    ((compGatesToCircuit (σ := Monotone.signature) .and .or rfl rfl C.gates).comp
      (monInitCircuit C))

private theorem comparatorToMonCircuit_spec {n : ℕ} (C : ComparatorCircuit n) (hC : C.IsMonotone) :
    (comparatorToMonCircuit C).Computes Monotone.interpretation (single C.eval) ∧
      (comparatorToMonCircuit C).size ≤ C.wires + C.size * C.wires := by
  refine ⟨fun x => ?_, ?_⟩
  · funext j
    fin_cases j
    simp only [comparatorToMonCircuit, Circuit.eval_comp, Circuit.eval_wiring,
      single, Function.comp_apply]
    rw [eval_compGatesToCircuit Monotone.interpretation .and .or rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl)]
    have hinit : (monInitCircuit C).eval Monotone.interpretation x =
        fun w => (C.init w).eval x := by
      funext w
      simp only [monInitCircuit, Circuit.eval_pi]
      cases hw : C.init w with
      | const b => rfl
      | pos i => rfl
      | neg i =>
        have hm := hC w
        simp [hw, WireInit.isMonotone] at hm
    rw [hinit]
    rfl
  · simp only [comparatorToMonCircuit, Circuit.size_comp]
    have hw0 : (Circuit.wiring Monotone.signature fun _ : Fin 1 => C.out).size = 0 := rfl
    have hinit : (monInitCircuit C).size ≤ C.wires :=
      size_pi_le_of_le_one _ fun w => by cases C.init w <;> simp
    have hgs := size_compGatesToCircuit_le (σ := Monotone.signature) .and .or rfl rfl C.gates
    rw [hw0]
    dsimp only [ComparatorCircuit.size]
    omega

/-- Factor-`1` formula compilers & base inclusions (`NC¹ ⊆ CC ⊆ P/poly`, `mNC¹ ⊆ mCC ⊆ mP/poly`). -/
theorem formula_compilers_and_class_inclusions :
    (∀ {n : ℕ} (F : Formula Boolean.signature n), ∃ C : ComparatorCircuit n,
      C.Computes (F.eval Boolean.interpretation) ∧ C.inputWireCount = F.leafSize ∧
      C.size = F.cost Boolean.binaryCost ∧ C.wires ≤ F.size + 1) ∧
    (∀ {n : ℕ} (F : Formula Monotone.signature n), ∃ C : ComparatorCircuit n,
      C.IsMonotone ∧ C.Computes (F.eval Monotone.interpretation) ∧
      C.inputWireCount = F.leafSize ∧ C.size ≤ F.size ∧ C.wires ≤ F.size + 1) ∧
    Boolean.NC 1 ⊆ ComparatorP ∧ Monotone.MonotoneNC 1 ⊆ MonotoneCC ∧
    MonotoneCC ⊆ ComparatorP ∧ MonotoneCC ⊆ Monotone.MonotonePPoly ∧
    ComparatorP ⊆ Boolean.PPoly := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n F
    obtain ⟨he, hl, hc, hw⟩ := compileBoolFormula_spec F true
    exact ⟨compileBoolFormula true F, he, hl, hc, hw⟩
  · intro n F
    exact ⟨compileMonotoneFormula F, compileMonotoneFormula_spec F⟩
  · rintro L ⟨c, _, _, hC⟩
    refine ⟨fun n => 2 ^ (c * (Nat.log 2 n + 1)), polynomiallyBounded_two_pow_mul_log c,
      fun n => ?_⟩
    obtain ⟨D, hDc, hDd, -⟩ := hC n
    let F := D.toFormula 0
    obtain ⟨he, -, hc, hw⟩ := compileBoolFormula_spec F true
    have hfan : D.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two D
    have hFsz : F.size < 2 ^ (c * (Nat.log 2 n + 1)) :=
      (Circuit.size_toFormula_lt D 0 hfan le_rfl).trans_le
        (Nat.pow_le_pow_right (by omega) (by simpa using hDd))
    have hcost_le : F.cost Boolean.binaryCost ≤ F.size := by
      rw [← F.cost_one]
      have hmono : ∀ G : Formula Boolean.signature n,
          G.cost Boolean.binaryCost ≤ G.cost (fun _ => 1) := by
        intro G
        induction G with
        | input _ => rfl
        | gate op args ih =>
          simp only [Formula.cost_gate]
          have hop : ∀ o : Boolean.Op, Boolean.binaryCost o ≤ 1 := fun o => by
            cases o with
            | const _ => simp
            | not => simp
            | and => simp
            | or => simp
          exact Nat.add_le_add (Finset.sum_le_sum fun j _ => ih j) (hop op)
      exact hmono F
    exact ⟨compileBoolFormula true F, fun x => (he x).trans (hDc.toFormula 0 x),
      hw.trans hFsz, (hc.trans_le hcost_le).trans hFsz.le⟩
  · rintro L ⟨c, _, _, hC⟩
    refine ⟨fun n => 2 ^ (c * (Nat.log 2 n + 1)), polynomiallyBounded_two_pow_mul_log c,
      fun n => ?_⟩
    obtain ⟨D, hDc, hDd, -⟩ := hC n
    let F := D.toFormula 0
    obtain ⟨hm, he, -, hs, hw⟩ := compileMonotoneFormula_spec F
    have har : ∀ o : Monotone.Op, Monotone.signature.Arity o ≤ 2 := fun o => by
      cases o with
      | const _ => simp
      | and => simp
      | or => simp
    have hfan : D.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le har D
    have hFsz : F.size < 2 ^ (c * (Nat.log 2 n + 1)) :=
      (Circuit.size_toFormula_lt D 0 hfan le_rfl).trans_le
        (Nat.pow_le_pow_right (by omega) (by simpa using hDd))
    exact ⟨compileMonotoneFormula F, hm, fun x => (he x).trans (hDc.toFormula 0 x),
      hw.trans hFsz, hs.trans hFsz.le⟩
  · rintro L ⟨s, hs, hL⟩
    refine ⟨s, hs, fun n => ?_⟩
    obtain ⟨C, _, hcomp, hw, hsz⟩ := hL n
    exact ⟨C, hcomp, hw, hsz⟩
  · rintro L ⟨s, hs, hL⟩
    refine ⟨fun n => s n + s n * s n, by fun_prop, fun n => ?_⟩
    obtain ⟨C, hm, hcomp, hw, hsz⟩ := hL n
    obtain ⟨hDc, hDsz⟩ := comparatorToMonCircuit_spec C hm
    refine ⟨comparatorToMonCircuit C, fun x => (hDc x).trans ?_, ?_⟩
    · funext j; fin_cases j; simp [single, hcomp x]
    · exact hDsz.trans (Nat.add_le_add hw (Nat.mul_le_mul hsz hw))
  · intro L ⟨s, hs, hL⟩
    rw [Boolean.mem_PPoly_iff_exists_circuits]
    choose C hcomp hw hsz using hL
    refine ⟨fun n => comparatorToBoolCircuit (C n), fun n => s n + s n * s n, by fun_prop,
      fun n => ?_⟩
    obtain ⟨hDc, hDsz⟩ := comparatorToBoolCircuit_spec (C n)
    refine ⟨hDsz.trans (Nat.add_le_add (hw n) (Nat.mul_le_mul (hsz n) (hw n))),
      fun x => (hDc x).trans ?_⟩
    funext j; fin_cases j; simp [single, hcomp n x]

/-! ### Explicit `PARITY`, `TH₂`, and `MAJ` comparator circuits and formula separations -/

private def xorStepGates {W : ℕ} (p np xk nk : Fin W)
    (hp_nk : p ≠ nk) (hnp_xk : np ≠ xk) (hp_np : p ≠ np) (hnk_xk : nk ≠ xk) :
    List (ComparatorGate W) :=
  [⟨p, nk, hp_nk⟩, ⟨np, xk, hnp_xk⟩, ⟨p, np, hp_np⟩, ⟨nk, xk, hnk_xk⟩]

private theorem evalGates_xorStepGates {W : ℕ} {p np xk nk : Fin W}
    (hp_nk : p ≠ nk) (hnp_xk : np ≠ xk) (hp_np : p ≠ np) (hnk_xk : nk ≠ xk)
    (hp_xk : p ≠ xk) (hnp_nk : np ≠ nk) (s : Fin W → Bool) {a b : Bool}
    (ha : s p = a) (hna : s np = !a) (hb : s xk = b) (hnb : s nk = !b) :
    let s' := evalGates (xorStepGates p np xk nk hp_nk hnp_xk hp_np hnk_xk) s
    s' np = (a ^^ b) ∧ s' nk = !(a ^^ b) ∧
      ∀ w, w ≠ p → w ≠ np → w ≠ xk → w ≠ nk → s' w = s w := by
  dsimp only [xorStepGates, evalGates]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ComparatorGate.apply, hnp_xk, hp_np, hp_np.symm, hnk_xk.symm,
      hp_xk, hp_xk.symm, hnp_nk, ↓reduceIte, ha, hna, hb, hnb]
    cases a <;> cases b <;> rfl
  · simp only [ComparatorGate.apply, hp_nk.symm, hnp_xk.symm, hp_np.symm,
      hnk_xk, hnk_xk.symm, hp_xk.symm, hnp_nk, hnp_nk.symm, ↓reduceIte, ha, hna, hb, hnb]
    cases a <;> cases b <;> rfl
  · intro w hwp hwnp hwxk hwnk
    simp [ComparatorGate.apply, hwp, hwnp, hwxk, hwnk]

private def parityPosIdx (k : ℕ) : ℕ := if k = 0 then 0 else 2 * k - 1

private theorem parityPosIdx_le (k : ℕ) : parityPosIdx k ≤ 2 * k := by
  unfold parityPosIdx
  split_ifs with hk
  · omega
  · omega

private def parityPrefixGates {n : ℕ} : (m : ℕ) → m < n → List (ComparatorGate (2 * n))
  | 0, _ => []
  | k + 1, hk =>
    let hle := parityPosIdx_le k
    let p : Fin (2 * n) := ⟨parityPosIdx k, by omega⟩
    let np : Fin (2 * n) := ⟨2 * k + 1, by omega⟩
    let xk : Fin (2 * n) := ⟨2 * (k + 1), by omega⟩
    let nk : Fin (2 * n) := ⟨2 * (k + 1) + 1, by omega⟩
    parityPrefixGates k (by omega) ++
      xorStepGates p np xk nk
        (fun h => by have hv := congrArg Fin.val h; dsimp only [p, nk] at hv; omega)
        (fun h => by have hv := congrArg Fin.val h; dsimp only [np, xk] at hv; omega)
        (fun h => by have hv := congrArg Fin.val h; dsimp only [p, np] at hv; omega)
        (fun h => by have hv := congrArg Fin.val h; dsimp only [nk, xk] at hv; omega)

private theorem length_parityPrefixGates {n : ℕ} (m : ℕ) (hm : m < n) :
    (parityPrefixGates m hm).length = 4 * m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [parityPrefixGates, List.length_append, ih (by omega), xorStepGates,
      List.length_cons, List.length_nil]
    omega

private theorem evalGates_parityPrefixGates {n : ℕ} (x : BitString n) :
    ∀ (m : ℕ) (hm : m < n),
      let s₀ : Fin (2 * n) → Bool := fun w =>
        if w.val % 2 = 0 then x ⟨w.val / 2, by omega⟩ else !(x ⟨w.val / 2, by omega⟩)
      let s := evalGates (parityPrefixGates m hm) s₀
      let pref := parityOn (Finset.univ.filter fun i : Fin n => i.val ≤ m) x
      s ⟨parityPosIdx m, by have := parityPosIdx_le m; omega⟩ = pref ∧
      s ⟨2 * m + 1, by omega⟩ = !pref ∧
      ∀ w : Fin (2 * n), 2 * (m + 1) ≤ w.val → s w = s₀ w
  | 0, hm => by
    intro s₀ s pref
    have hpref : pref = x ⟨0, hm⟩ := by
      have hset : (Finset.univ.filter fun i : Fin n => i.val ≤ 0) = insert ⟨0, hm⟩ ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_empty,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      dsimp only [pref]
      rw [hset, parityOn_insert (Finset.notMem_empty _), parityOn_empty, Bool.xor_false]
    refine ⟨?_, ?_, fun _ _ => rfl⟩
    · dsimp only [s, parityPrefixGates, evalGates, s₀, parityPosIdx]
      simp [hpref]
    · dsimp only [s, parityPrefixGates, evalGates, s₀]
      simp [hpref]
  | k + 1, hm => by
    intro s₀ s pref
    obtain ⟨hpos_k, hneg_k, hrest_k⟩ := evalGates_parityPrefixGates x k (by omega)
    have hle_k := parityPosIdx_le k
    let p : Fin (2 * n) := ⟨parityPosIdx k, by omega⟩
    let np : Fin (2 * n) := ⟨2 * k + 1, by omega⟩
    let xk : Fin (2 * n) := ⟨2 * (k + 1), by omega⟩
    let nk : Fin (2 * n) := ⟨2 * (k + 1) + 1, by omega⟩
    have hxk_init : evalGates (parityPrefixGates k (by omega)) s₀ xk = x ⟨k + 1, hm⟩ := by
      rw [hrest_k xk (by dsimp only [xk]; omega)]
      have hev : (2 * (k + 1)) % 2 = 0 := by omega
      have hdiv : (2 * (k + 1)) / 2 = k + 1 := by omega
      dsimp only [s₀, xk]
      simp [hev, hdiv]
    have hnk_init : evalGates (parityPrefixGates k (by omega)) s₀ nk = !(x ⟨k + 1, hm⟩) := by
      rw [hrest_k nk (by dsimp only [nk]; omega)]
      have hodd : (2 * (k + 1) + 1) % 2 = 1 := by omega
      have hdiv : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
      dsimp only [s₀, nk]
      simp [hodd, hdiv]
    have hstep := evalGates_xorStepGates
      (p := p) (np := np) (xk := xk) (nk := nk)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [p, nk] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [np, xk] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [p, np] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [nk, xk] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [p, xk] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [np, nk] at hv; omega)
      (evalGates (parityPrefixGates k (by omega)) s₀)
      hpos_k hneg_k hxk_init hnk_init
    have hpref_eq : pref =
        (parityOn (Finset.univ.filter fun i : Fin n => i.val ≤ k) x ^^ x ⟨k + 1, hm⟩) := by
      have hins : (Finset.univ.filter fun i : Fin n => i.val ≤ k + 1) =
          insert (⟨k + 1, hm⟩ : Fin n) (Finset.univ.filter fun i : Fin n => i.val ≤ k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k + 1, hm⟩ : Fin n) ∉ Finset.univ.filter fun i : Fin n => i.val ≤ k := by
        simp
      rw [show pref = parityOn (Finset.univ.filter fun i : Fin n => i.val ≤ k + 1) x from rfl,
        hins, parityOn_insert hnot, Bool.xor_comm]
    have hnp_eq : (⟨parityPosIdx (k + 1), by have := parityPosIdx_le (k + 1); omega⟩ :
        Fin (2 * n)) = np := by
      ext; dsimp only [np, parityPosIdx]; simp; omega
    dsimp only [s, parityPrefixGates]
    rw [evalGates_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [hnp_eq]; exact hstep.1.trans hpref_eq.symm
    · exact hstep.2.1.trans (congrArg Bool.not hpref_eq.symm)
    · intro w hw
      have hwp : w ≠ p := fun h => by have hv := congrArg Fin.val h; dsimp only [p] at hv; omega
      have hwnp : w ≠ np := fun h => by have hv := congrArg Fin.val h; dsimp only [np] at hv; omega
      have hwxk : w ≠ xk := fun h => by have hv := congrArg Fin.val h; dsimp only [xk] at hv; omega
      have hwnk : w ≠ nk := fun h => by have hv := congrArg Fin.val h; dsimp only [nk] at hv; omega
      exact (hstep.2.2 w hwp hwnp hwxk hwnk).trans (hrest_k w (by omega))

private def bubbleGates {n : ℕ} : (m : ℕ) → m < n → List (ComparatorGate n)
  | 0, _ => []
  | k + 1, hk =>
    bubbleGates k (by omega) ++
      [⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, by simp [Fin.ext_iff]⟩]

private theorem length_bubbleGates {n : ℕ} (m : ℕ) (hm : m < n) :
    (bubbleGates m hm).length = m := by
  induction m with
  | zero => rfl
  | succ k ih => simp [bubbleGates, ih (by omega)]

private theorem evalGates_bubbleGates_spec {n : ℕ} (s : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m < n),
      let s' := evalGates (bubbleGates m hm) s
      (s' ⟨m, hm⟩ = true ↔ ∃ i : Fin n, i.val ≤ m ∧ s i = true) ∧
      (∀ w : Fin n, m < w.val → s' w = s w) ∧
      (∀ w : Fin n, w.val < m → s' w = true → s' ⟨m, hm⟩ = true)
  | 0, hm => by
    refine ⟨?_, fun _ _ => rfl, fun w hw => by omega⟩
    simp only [bubbleGates, evalGates]
    exact ⟨fun h => ⟨⟨0, hm⟩, le_rfl, h⟩, fun ⟨i, hi, hs⟩ => by
      have : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      rwa [← this]⟩
  | k + 1, hm => by
    obtain ⟨hmax_k, hrest_k, himp_k⟩ := evalGates_bubbleGates_spec s k (by omega)
    set sk := evalGates (bubbleGates k (by omega)) s
    let g : ComparatorGate n := ⟨⟨k, by omega⟩, ⟨k + 1, hm⟩, by simp [Fin.ext_iff]⟩
    have hs'_eq : evalGates (bubbleGates (k + 1) hm) s = g.apply sk := by
      simp [bubbleGates, evalGates_append, evalGates, g, sk]
    have hsk1 : sk ⟨k + 1, hm⟩ = s ⟨k + 1, hm⟩ := hrest_k ⟨k + 1, hm⟩ (by simp)
    rw [hs'_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (⟨k + 1, hm⟩ : Fin n) = g.second from rfl, ComparatorGate.apply_second,
        Bool.or_eq_true]
      change sk ⟨k, by omega⟩ = true ∨ sk ⟨k + 1, hm⟩ = true ↔ _
      rw [hmax_k, hsk1]
      constructor
      · rintro (⟨i, hi, hsi⟩ | hsk)
        · exact ⟨i, by omega, hsi⟩
        · exact ⟨⟨k + 1, hm⟩, le_rfl, hsk⟩
      · rintro ⟨i, hi, hsi⟩
        rcases eq_or_lt_of_le hi with heq | hlt
        · right; have : i = ⟨k + 1, hm⟩ := Fin.ext heq; rwa [← this]
        · left; exact ⟨i, by omega, hsi⟩
    · intro w hw
      rw [ComparatorGate.apply_of_ne g sk
        (fun h => by have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
        (fun h => by have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)]
      exact hrest_k w (by omega)
    · intro w hw htrue
      rw [show (⟨k + 1, hm⟩ : Fin n) = g.second from rfl, ComparatorGate.apply_second]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hw) with heq | hlt
      · have hw_eq : w = g.first := Fin.ext heq
        rw [hw_eq, ComparatorGate.apply_first, Bool.and_eq_true] at htrue
        simp [htrue.1]
      · rw [ComparatorGate.apply_of_ne g sk
          (fun h => by have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)
          (fun h => by have hv := congrArg Fin.val h; dsimp only [g] at hv; omega)] at htrue
        have hk_true : sk g.first = true := himp_k w hlt htrue
        simp [hk_true]

private def bitonicLayerGatesAux (A : ℕ) (asc : Bool) : List (ComparatorGate (A + A)) :=
  (List.finRange A).map fun i =>
    let l := Fin.castAdd A i
    let r := Fin.natAdd A i
    have hlr : l ≠ r := fun h => by
      have hv := congrArg Fin.val h
      have hi := i.isLt
      dsimp only [l, r] at hv
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    if asc then ⟨l, r, hlr⟩ else ⟨r, l, hlr.symm⟩

private abbrev bitonicLayerGates (m : ℕ) (asc : Bool) :
    List (ComparatorGate (BitonicSort.arity m + BitonicSort.arity m)) :=
  bitonicLayerGatesAux (BitonicSort.arity m) asc

private theorem evalGates_bitonicLayerGatesAux (A : ℕ) (asc : Bool) (s : Fin (A + A) → Bool) :
    evalGates (bitonicLayerGatesAux A asc) s = BitonicSort.compareLayer id asc s := by
  let stepGate (i : Fin A) : ComparatorGate (A + A) :=
    let l := Fin.castAdd A i
    let r := Fin.natAdd A i
    have hlr : l ≠ r := fun h => by
      have hv := congrArg Fin.val h
      have hi := i.isLt
      dsimp only [l, r] at hv
      rw [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    if asc then ⟨l, r, hlr⟩ else ⟨r, l, hlr.symm⟩
  have hprefix : ∀ k (hk : k ≤ A),
      ∀ i : Fin A,
        (evalGates (((List.finRange A).take k).map stepGate) s (Fin.castAdd A i) =
          if i.val < k then BitonicSort.compareLayer id asc s (Fin.castAdd A i)
          else s (Fin.castAdd A i)) ∧
        (evalGates (((List.finRange A).take k).map stepGate) s (Fin.natAdd A i) =
          if i.val < k then BitonicSort.compareLayer id asc s (Fin.natAdd A i)
          else s (Fin.natAdd A i)) := by
    intro k hk
    induction k with
    | zero =>
      intro i
      simp only [List.take_zero, List.map_nil, evalGates, Nat.not_lt_zero, ↓reduceIte, and_self]
    | succ k ih =>
      have hk_lt : k < (List.finRange A).length := by rw [List.length_finRange]; omega
      intro i
      rw [List.take_succ_eq_append_getElem hk_lt, List.map_append, evalGates_append]
      simp only [List.getElem_finRange, List.map_singleton, evalGates]
      let ik : Fin A := ⟨k, by omega⟩
      have hcast_ik : (Fin.cast (List.length_finRange) ⟨k, hk_lt⟩ : Fin A) = ik := Fin.ext rfl
      rw [hcast_ik]
      have ih' := ih (by omega)
      set prev := evalGates (((List.finRange A).take k).map stepGate) s
      by_cases hik : i = ik
      · subst hik
        have hprev_l : prev (Fin.castAdd A ik) = s (Fin.castAdd A ik) := by
          simpa [ik] using (ih' ik).1
        have hprev_r : prev (Fin.natAdd A ik) = s (Fin.natAdd A ik) := by
          simpa [ik] using (ih' ik).2
        have hlt_ok : ik.val < k + 1 := by dsimp only [ik]; omega
        simp only [hlt_ok, ↓reduceIte]
        have hlr_ik : Fin.castAdd A ik ≠ Fin.natAdd A ik := fun h => by
          have hv := congrArg Fin.val h
          have hk_lt' := ik.isLt
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
        cases asc
        · dsimp only [stepGate, ComparatorGate.apply, BitonicSort.compareLayer,
            BitonicSort.compareLayer.source, Function.comp_apply, id_eq]
          rw [Fin.addCases_left, Fin.addCases_right, apply_ite s, apply_ite s]
          simp only [Bool.false_eq_true, ↓reduceIte, hlr_ik, hprev_l, hprev_r]
          cases s (Fin.castAdd A ik) <;> cases s (Fin.natAdd A ik) <;> decide
        · dsimp only [stepGate, ComparatorGate.apply, BitonicSort.compareLayer,
            BitonicSort.compareLayer.source, Function.comp_apply, id_eq]
          rw [Fin.addCases_left, Fin.addCases_right, apply_ite s, apply_ite s]
          simp only [↓reduceIte, hlr_ik.symm, hprev_l, hprev_r]
          cases s (Fin.castAdd A ik) <;> cases s (Fin.natAdd A ik) <;> decide
      · have hik_val : i.val ≠ k := fun h => hik (Fin.ext h)
        have hstep_ne : ∀ w : Fin (A + A),
            w ≠ Fin.castAdd A ik → w ≠ Fin.natAdd A ik →
              w ≠ (stepGate ik).first ∧ w ≠ (stepGate ik).second := by
          intro w h1 h2
          cases asc
          · exact ⟨h2, h1⟩
          · exact ⟨h1, h2⟩
        have hcl : Fin.castAdd A i ≠ Fin.castAdd A ik := fun h =>
          hik ((Fin.castAdd_injective A A) h)
        have hcr : Fin.castAdd A i ≠ Fin.natAdd A ik := fun h => by
          have hv := congrArg Fin.val h; have := i.isLt
          rw [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
        have hnl : Fin.natAdd A i ≠ Fin.castAdd A ik := fun h => by
          have hv := congrArg Fin.val h; have := ik.isLt
          rw [Fin.val_natAdd, Fin.val_castAdd] at hv; omega
        have hnr : Fin.natAdd A i ≠ Fin.natAdd A ik := fun h =>
          hik ((Fin.natAdd_injective A A) h)
        obtain ⟨hne1, hne2⟩ := hstep_ne (Fin.castAdd A i) hcl hcr
        obtain ⟨hne3, hne4⟩ := hstep_ne (Fin.natAdd A i) hnl hnr
        rw [ComparatorGate.apply_of_ne _ _ hne1 hne2, ComparatorGate.apply_of_ne _ _ hne3 hne4,
          (ih' i).1, (ih' i).2]
        have hiff : (i.val < k) ↔ (i.val < k + 1) := by omega
        simp [hiff]
  have hall := hprefix A le_rfl
  have htake : (List.finRange A).take A = List.finRange A :=
    List.take_of_length_le (by simp)
  funext w
  cases w using Fin.addCases with
  | left i =>
    have hi := (hall i).1
    rw [htake, ite_eq_left i.isLt] at hi
    exact hi
  | right i =>
    have hi := (hall i).2
    rw [htake, ite_eq_left i.isLt] at hi
    exact hi

private theorem evalGates_bitonicLayerGates (m : ℕ) (asc : Bool)
    (s : Fin (BitonicSort.arity m + BitonicSort.arity m) → Bool) :
    evalGates (bitonicLayerGates m asc) s = BitonicSort.compareLayer id asc s :=
  evalGates_bitonicLayerGatesAux (BitonicSort.arity m) asc s

private def bitonicMergeGates : (d : ℕ) → Bool → List (ComparatorGate (BitonicSort.arity d))
  | 0, _ => []
  | d + 1, asc =>
    show List (ComparatorGate (BitonicSort.arity d + BitonicSort.arity d)) from
      bitonicLayerGates d asc ++
        (bitonicMergeGates d asc).map (liftGateLeft (BitonicSort.arity d)) ++
        (bitonicMergeGates d asc).map (liftGateRight (BitonicSort.arity d))

private def bitonicSortGates : (d : ℕ) → Bool → List (ComparatorGate (BitonicSort.arity d))
  | 0, _ => []
  | d + 1, asc =>
    let mg : List (ComparatorGate (BitonicSort.arity d + BitonicSort.arity d)) :=
      bitonicMergeGates (d + 1) asc
    show List (ComparatorGate (BitonicSort.arity d + BitonicSort.arity d)) from
      (bitonicSortGates d true).map (liftGateLeft (BitonicSort.arity d)) ++
        (bitonicSortGates d false).map (liftGateRight (BitonicSort.arity d)) ++ mg

private theorem evalGates_bitonicMergeGates :
    ∀ (d : ℕ) (asc : Bool) (s : Fin (BitonicSort.arity d) → Bool),
      evalGates (bitonicMergeGates d asc) s = BitonicSort.merge id d asc s
  | 0, _, _ => rfl
  | d + 1, asc, s => by
    let s' : Fin (BitonicSort.arity d + BitonicSort.arity d) → Bool := s
    change evalGates (W := BitonicSort.arity d + BitonicSort.arity d)
      (bitonicLayerGates d asc ++
        (bitonicMergeGates d asc).map (liftGateLeft (BitonicSort.arity d)) ++
        (bitonicMergeGates d asc).map (liftGateRight (BitonicSort.arity d))) s' =
      BitonicSort.merge id (d + 1) asc s'
    rw [evalGates_append, evalGates_append, evalGates_bitonicLayerGates]
    dsimp only [BitonicSort.merge]
    set c := BitonicSort.compareLayer id asc s'
    have happ : c = Fin.append (c ∘ Fin.castAdd (BitonicSort.arity d))
        (c ∘ Fin.natAdd (BitonicSort.arity d)) :=
      (Fin.append_castAdd_natAdd (f := c)).symm
    conv_lhs => rw [happ]
    rw [evalGates_liftGateLeft, evalGates_liftGateRight,
      evalGates_bitonicMergeGates d asc, evalGates_bitonicMergeGates d asc]

private theorem evalGates_bitonicSortGates :
    ∀ (d : ℕ) (asc : Bool) (s : Fin (BitonicSort.arity d) → Bool),
      evalGates (bitonicSortGates d asc) s = BitonicSort.sort id d asc s
  | 0, _, _ => rfl
  | d + 1, asc, s => by
    let s' : Fin (BitonicSort.arity d + BitonicSort.arity d) → Bool := s
    let mg : List (ComparatorGate (BitonicSort.arity d + BitonicSort.arity d)) :=
      bitonicMergeGates (d + 1) asc
    change evalGates (W := BitonicSort.arity d + BitonicSort.arity d)
      ((bitonicSortGates d true).map (liftGateLeft (BitonicSort.arity d)) ++
        (bitonicSortGates d false).map (liftGateRight (BitonicSort.arity d)) ++ mg) s' =
      BitonicSort.sort id (d + 1) asc s'
    rw [evalGates_append, evalGates_append]
    have happ : s' = Fin.append (s' ∘ Fin.castAdd (BitonicSort.arity d))
        (s' ∘ Fin.natAdd (BitonicSort.arity d)) :=
      (Fin.append_castAdd_natAdd (f := s')).symm
    conv_lhs => rw [happ]
    rw [evalGates_liftGateLeft, evalGates_liftGateRight,
      evalGates_bitonicSortGates d true, evalGates_bitonicSortGates d false]
    exact evalGates_bitonicMergeGates (d + 1) asc _

private theorem two_mul_length_bitonicMergeGates (d : ℕ) (asc : Bool) :
    2 * (bitonicMergeGates d asc).length = d * 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hlen : (bitonicMergeGates (d + 1) asc).length =
        2 ^ d + (bitonicMergeGates d asc).length + (bitonicMergeGates d asc).length := by
      change List.length (α := ComparatorGate (BitonicSort.arity d + BitonicSort.arity d))
        (bitonicLayerGates d asc ++
          (bitonicMergeGates d asc).map (liftGateLeft (BitonicSort.arity d)) ++
          (bitonicMergeGates d asc).map (liftGateRight (BitonicSort.arity d))) = _
      simp only [List.length_append, List.length_map, bitonicLayerGates, bitonicLayerGatesAux,
        List.length_finRange, BitonicSort.arity_eq_two_pow]
    rw [hlen, Nat.pow_succ]
    nlinarith

private theorem four_mul_length_bitonicSortGates (d : ℕ) (asc : Bool) :
    4 * (bitonicSortGates d asc).length = d * (d + 1) * 2 ^ d := by
  induction d generalizing asc with
  | zero => rfl
  | succ d ih =>
    let mg : List (ComparatorGate (BitonicSort.arity d + BitonicSort.arity d)) :=
      bitonicMergeGates (d + 1) asc
    have hlen : (bitonicSortGates (d + 1) asc).length =
        (bitonicSortGates d true).length + (bitonicSortGates d false).length + mg.length := by
      change List.length (α := ComparatorGate (BitonicSort.arity d + BitonicSort.arity d))
        ((bitonicSortGates d true).map (liftGateLeft (BitonicSort.arity d)) ++
          (bitonicSortGates d false).map (liftGateRight (BitonicSort.arity d)) ++ mg) = _
      simp only [List.length_append, List.length_map]
    have ih_t := ih true
    have ih_f := ih false
    have hm : 2 * mg.length = (d + 1) * 2 ^ (d + 1) := two_mul_length_bitonicMergeGates (d + 1) asc
    rw [hlen]
    rw [Nat.pow_succ] at hm ⊢
    nlinarith

private def castGate {W₁ W₂ : ℕ} (h : W₁ = W₂) (g : ComparatorGate W₁) : ComparatorGate W₂ where
  first := Fin.cast h g.first
  second := Fin.cast h g.second
  ne := fun heq => g.ne (Fin.ext (by simpa using congrArg Fin.val heq))

private theorem evalGates_castGate {W₁ W₂ : ℕ} (h : W₁ = W₂) (gs : List (ComparatorGate W₁))
    (s : Fin W₂ → Bool) :
    evalGates (gs.map (castGate h)) s = evalGates gs (s ∘ Fin.cast h) ∘ Fin.cast h.symm := by
  subst h
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih => exact ih (g.apply s)

private theorem sorted_midpoint_eq_majority (d : ℕ) (s : Fin (2 ^ d) → Bool) (hs : Monotone s) :
    s ⟨2 ^ d / 2, Nat.div_lt_self (Nat.two_pow_pos d) (by decide)⟩ =
      decide ((2 ^ d + 1) / 2 ≤ ∑ w : Fin (2 ^ d), (s w).toNat) := by
  let mid : Fin (2 ^ d) := ⟨2 ^ d / 2, Nat.div_lt_self (Nat.two_pow_pos d) (by decide)⟩
  change s mid = decide ((2 ^ d + 1) / 2 ≤ ∑ w : Fin (2 ^ d), (s w).toNat)
  have hcard_ge (k : ℕ) :
      (Finset.univ.filter fun w : Fin (2 ^ d) => k ≤ w.val).card = 2 ^ d - k := by
    have hbij : (Finset.univ.filter fun w : Fin (2 ^ d) => k ≤ w.val).card =
        (Finset.Ico k (2 ^ d)).card := by
      refine Finset.card_bij (fun w _ => w.val) (fun w hw => ?_)
        (fun _ _ _ _ h => Fin.ext h) (fun m hm => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_Ico.mpr ⟨hw, w.isLt⟩
      · obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  have hthresh : 2 ^ d - mid.val = (2 ^ d + 1) / 2 := by
    cases d with
    | zero => rfl
    | succ m =>
      change 2 ^ (m + 1) - 2 ^ (m + 1) / 2 = (2 ^ (m + 1) + 1) / 2
      rw [Nat.pow_succ]
      omega
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hthresh]
  constructor
  · intro htrue
    let hiSet : Finset (Fin (2 ^ d)) := Finset.univ.filter fun w => mid.val ≤ w.val
    have hcard : hiSet.card = 2 ^ d - mid.val := hcard_ge mid.val
    calc 2 ^ d - mid.val = ∑ _w ∈ hiSet, 1 := by simp [hcard]
      _ ≤ ∑ w ∈ hiSet, (s w).toNat := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hle : mid ≤ w := (Finset.mem_filter.mp hw).2
          have hsw : s w = true := Bool.eq_true_of_true_le (htrue ▸ hs hle)
          simp [hsw]
      _ ≤ ∑ w : Fin (2 ^ d), (s w).toNat :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro hge
    by_contra hnot
    have hfalse : s mid = false := Bool.eq_false_iff.mpr hnot
    let hiStrict : Finset (Fin (2 ^ d)) := Finset.univ.filter fun w => mid.val + 1 ≤ w.val
    have hsum_le : (∑ w : Fin (2 ^ d), (s w).toNat) ≤ hiStrict.card := by
      calc ∑ w : Fin (2 ^ d), (s w).toNat
          = ∑ w ∈ hiStrict, (s w).toNat := by
            refine (Finset.sum_subset (Finset.subset_univ hiStrict) fun w _ hw => ?_).symm
            have hle : w ≤ mid := not_lt.mp fun hlt =>
              hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt hlt⟩)
            have hsw : s w = false := Bool.eq_false_iff.mpr fun ht =>
              Bool.noConfusion ((Bool.eq_true_of_true_le (ht ▸ hs hle)).symm.trans hfalse)
            simp [hsw]
        _ ≤ ∑ _w ∈ hiStrict, 1 := Finset.sum_le_sum fun w _ => by cases s w <;> decide
        _ = hiStrict.card := by simp
    have hcard : hiStrict.card = 2 ^ d - (mid.val + 1) := hcard_ge (mid.val + 1)
    have hmid_lt : mid.val < 2 ^ d := mid.isLt
    omega

/-- Comparator-vs-formula gaps on `parity n`, `threshold n 2`, and `majority (2 ^ d)`. -/
theorem parity_threshold_majority_comparator_separations :
    (∀ n, 1 ≤ n → (∃ C : ComparatorCircuit n,
        C.Computes (Cslib.parity n) ∧ C.wires = 2 * n ∧ C.size = 4 * (n - 1)) ∧
      ∀ F : Formula Boolean.signature n,
        F.Computes Boolean.interpretation (Cslib.parity n) → n ^ 2 ≤ F.leafSize) ∧
    (∀ n, 2 ≤ n → (∃ C : ComparatorCircuit n,
        C.IsMonotone ∧ C.Computes (Cslib.threshold n 2) ∧ C.wires = n ∧ C.size = 2 * n - 3) ∧
      ∀ F : Formula Monotone.signature n,
        F.Computes Monotone.interpretation (Cslib.threshold n 2) →
          (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (F.leafSize : ℝ)) ∧
    (∀ d, (∃ C : ComparatorCircuit (2 ^ d), C.IsMonotone ∧
        C.Computes (Cslib.majority (2 ^ d)) ∧ C.wires = 2 ^ d ∧
        C.size = d * (d + 1) * 2 ^ d / 4) ∧
      ∀ F : Formula Boolean.signature (2 ^ d),
        F.Computes Boolean.interpretation (Cslib.majority (2 ^ d)) →
          (2 ^ d + 1) ^ 2 / 4 ≤ F.leafSize) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, fun F hF => Boolean.sq_le_leafSize_of_computes_parity hF⟩
    let C : ComparatorCircuit n :=
      { wires := 2 * n
        init := fun w =>
          if w.val % 2 = 0 then .pos ⟨w.val / 2, by omega⟩ else .neg ⟨w.val / 2, by omega⟩
        gates := parityPrefixGates (n - 1) (by omega)
        out := ⟨parityPosIdx (n - 1), by have := parityPosIdx_le (n - 1); omega⟩ }
    refine ⟨C, fun x => ?_, rfl, length_parityPrefixGates (n - 1) (by omega)⟩
    have hinit : (fun w : Fin (2 * n) => (C.init w).eval x) =
        fun w => if w.val % 2 = 0 then x ⟨w.val / 2, by omega⟩
          else !(x ⟨w.val / 2, by omega⟩) := by
      funext w
      dsimp only [C]
      split_ifs <;> rfl
    have hspec := (evalGates_parityPrefixGates x (n - 1) (by omega)).1
    change evalGates (parityPrefixGates (n - 1) (by omega)) (fun w => (C.init w).eval x) C.out =
      Cslib.parity n x
    rw [hinit, hspec]
    have huniv : (Finset.univ.filter fun i : Fin n => i.val ≤ n - 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.le_sub_one_of_lt i.isLt)
    rw [huniv]
    rfl
  · intro n hn
    refine ⟨?_, fun F hF => Monotone.n_mul_logb_le_leafSize_threshold_two hF⟩
    let C : ComparatorCircuit n :=
      { wires := n
        init := fun i => .pos i
        gates := bubbleGates (n - 1) (by omega) ++ bubbleGates (n - 2) (by omega)
        out := ⟨n - 2, by omega⟩ }
    refine ⟨C, fun _ => rfl, fun x => ?_, rfl, ?_⟩
    · change evalGates (bubbleGates (n - 1) (by omega) ++ bubbleGates (n - 2) (by omega)) x
        ⟨n - 2, by omega⟩ = Cslib.threshold n 2 x
      rw [evalGates_append]
      set s₁ := evalGates (bubbleGates (n - 1) (by omega)) x
      obtain ⟨-, -, himp₁⟩ := evalGates_bubbleGates_spec x (n - 1) (by omega)
      obtain ⟨hmax₂, -, -⟩ := evalGates_bubbleGates_spec s₁ (n - 2) (by omega)
      have hcons : (∑ w : Fin n, (s₁ w).toNat) = BitString.weight x := by
        rw [sum_toNat_evalGates, BitString.weight, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x i <;> rfl
      rw [Bool.eq_iff_iff, hmax₂, Cslib.threshold_eq_true_iff, ← hcons]
      let last : Fin n := ⟨n - 1, by omega⟩
      have hsplit : (∑ w : Fin n, (s₁ w).toNat) =
          (∑ w ∈ Finset.univ.erase last, (s₁ w).toNat) + (s₁ last).toNat :=
        (Finset.sum_erase_add Finset.univ (fun w => (s₁ w).toNat) (Finset.mem_univ last)).symm
      constructor
      · rintro ⟨i, hi, hsi⟩
        have hlt : i.val < n - 1 := by omega
        have hlast_true : s₁ last = true := himp₁ i hlt hsi
        have hi_ne : i ≠ last := fun heq => hlt.ne (congrArg Fin.val heq)
        have hi_mem : i ∈ Finset.univ.erase last :=
          Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
        have herase_ge : 1 ≤ ∑ w ∈ Finset.univ.erase last, (s₁ w).toNat := by
          calc 1 = (s₁ i).toNat := by simp [hsi]
            _ ≤ ∑ w ∈ Finset.univ.erase last, (s₁ w).toNat :=
                Finset.single_le_sum (f := fun w => (s₁ w).toNat) (fun _ _ => Nat.zero_le _) hi_mem
        rw [hsplit]
        simp only [hlast_true, Bool.toNat_true]
        omega
      · intro hge2
        have hlast_le : (s₁ last).toNat ≤ 1 := by cases s₁ last <;> decide
        have herase_pos : 0 < ∑ w ∈ Finset.univ.erase last, (s₁ w).toNat := by omega
        obtain ⟨i, hi_mem, hi_pos⟩ := Finset.sum_pos_iff.mp herase_pos
        have hsi : s₁ i = true := by cases h : s₁ i <;> simp_all
        have hne : i.val ≠ n - 1 := by
          intro heq
          exact (Finset.mem_erase.mp hi_mem).1 (Fin.ext heq)
        have hi_lt := i.isLt
        exact ⟨i, by omega, hsi⟩
    · simp only [ComparatorCircuit.size, C, List.length_append, length_bubbleGates]
      omega
  · intro d
    refine ⟨?_, fun F hF => Boolean.sq_div_four_le_leafSize_of_computes_majority hF⟩
    have har : BitonicSort.arity d = 2 ^ d := BitonicSort.arity_eq_two_pow d
    let C : ComparatorCircuit (2 ^ d) :=
      { wires := 2 ^ d
        init := fun i => .pos i
        gates := (bitonicSortGates d true).map (castGate har)
        out := ⟨2 ^ d / 2, Nat.div_lt_self (Nat.two_pow_pos d) (by decide)⟩ }
    refine ⟨C, fun _ => rfl, fun x => ?_, rfl, ?_⟩
    · let s := evalGates C.gates x
      have hs_eq : s = BitonicSort.sort id d true (x ∘ Fin.cast har) ∘ Fin.cast har.symm := by
        dsimp only [s, C]
        rw [evalGates_castGate, evalGates_bitonicSortGates]
      have hs_mono : Monotone s := by
        intro i j hij
        rw [hs_eq]
        exact BitonicSort.monotone_sort id d (x ∘ Fin.cast har)
          (show Fin.cast har.symm i ≤ Fin.cast har.symm j from hij)
      have hcons : (∑ w : Fin (2 ^ d), (s w).toNat) = BitString.weight x := by
        dsimp only [s]
        rw [sum_toNat_evalGates, BitString.weight, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases x i <;> rfl
      change s C.out = Cslib.majority (2 ^ d) x
      rw [sorted_midpoint_eq_majority d s hs_mono, hcons]
      rfl
    · simp only [ComparatorCircuit.size, C, List.length_map]
      have h4 := four_mul_length_bitonicSortGates d true
      omega

/-! ### Cyclic `S³`-Lyapunov `gatedCompare` compiler (`MonotoneNL ⊆ ComparatorP`) -/

private def gatedCompare {W : ℕ} (a b xw nw : Fin W)
    (hab : a ≠ b) (hax : a ≠ xw) (hxw_nw : xw ≠ nw) : List (ComparatorGate W) :=
  [⟨a, xw, hax⟩, ⟨a, b, hab⟩, ⟨xw, nw, hxw_nw⟩, ⟨xw, a, hax.symm⟩]

private theorem evalGates_gatedCompare {W : ℕ} {a b xw nw : Fin W}
    (hab : a ≠ b) (hax : a ≠ xw) (hxw_nw : xw ≠ nw)
    (han : a ≠ nw) (hbx : b ≠ xw) (hbn : b ≠ nw)
    (s : Fin W → Bool) {E : Bool} (hxw : s xw = E) (hnw : s nw = !E) :
    let s' := evalGates (gatedCompare a b xw nw hab hax hxw_nw) s
    s' a = (if E then s a && s b else s a) ∧
    s' b = (if E then s a || s b else s b) ∧
    ∀ w, w ≠ a → w ≠ b → w ≠ xw → w ≠ nw → s' w = s w := by
  dsimp only [gatedCompare, evalGates]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ComparatorGate.apply, hab.symm, hax, hax.symm, hxw_nw.symm,
      han, han.symm, hbx, hbx.symm, hbn.symm, ↓reduceIte, hxw, hnw]
    cases E <;> cases s a <;> cases s b <;> rfl
  · simp only [ComparatorGate.apply, hab.symm, hbx, hbn, ↓reduceIte, hxw]
    cases E <;> cases s a <;> cases s b <;> rfl
  · intro w hwa hwb hwx hwn
    simp [ComparatorGate.apply, hwa, hwb, hwx, hwn]

private theorem evalGates_unchanged_above {W : ℕ} {H : ℕ} {gs : List (ComparatorGate W)}
    (hbelow : ∀ g ∈ gs, g.first.val < H ∧ g.second.val < H) (s : Fin W → Bool)
    {w : Fin W} (hw : H ≤ w.val) : evalGates gs s w = s w := by
  induction gs generalizing s with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨hf, hs⟩ := hbelow g List.mem_cons_self
    have h1 : w ≠ g.first := fun h => by rw [h] at hw; omega
    have h2 : w ≠ g.second := fun h => by rw [h] at hw; omega
    rw [evalGates, ih (fun g' hg' => hbelow g' (List.mem_cons_of_mem _ hg')),
      ComparatorGate.apply_of_ne g s h1 h2]

private def lyapunovPotential {S W : ℕ} (vis : Fin S × Fin S → Fin W) (s : Fin W → Bool) : ℕ :=
  ∑ p : Fin S × Fin S, (p.1.val + 1) * (s (vis p)).toNat

private theorem lyapunovPotential_step_push {S W : ℕ} (vis : Fin S × Fin S → Fin W)
    {p q : Fin S × Fin S} (hpq : q.1.val = p.1.val + 1)
    {s s' : Fin W → Bool} {E : Bool}
    (ha : s' (vis p) = if E then s (vis p) && s (vis q) else s (vis p))
    (hb : s' (vis q) = if E then s (vis p) || s (vis q) else s (vis q))
    (hrest : ∀ z : Fin S × Fin S, z ≠ p → z ≠ q → s' (vis z) = s (vis z)) :
    lyapunovPotential vis s ≤ lyapunovPotential vis s' ∧
    (lyapunovPotential vis s' = lyapunovPotential vis s →
      (∀ z, s' (vis z) = s (vis z)) ∧
      (E = true → s (vis p) = true → s (vis q) = true)) := by
  have hp_ne_q : p ≠ q := fun h => by rw [h] at hpq; omega
  let pair : Finset (Fin S × Fin S) := {p, q}
  have hsplit (st : Fin W → Bool) :
      lyapunovPotential vis st =
        (∑ z ∈ Finset.univ \ pair, (z.1.val + 1) * (st (vis z)).toNat) +
        ((p.1.val + 1) * (st (vis p)).toNat + (q.1.val + 1) * (st (vis q)).toNat) := by
    dsimp only [lyapunovPotential]
    rw [← Finset.sum_sdiff (Finset.subset_univ pair), Finset.sum_pair hp_ne_q, add_comm]
  have hsame : ∑ z ∈ Finset.univ \ pair, (z.1.val + 1) * (s' (vis z)).toNat =
      ∑ z ∈ Finset.univ \ pair, (z.1.val + 1) * (s (vis z)).toNat := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or, pair] at hz
    rw [hrest z hz.2.1 hz.2.2]
  by_cases hmove : E = true ∧ s (vis p) = true ∧ s (vis q) = false
  · obtain ⟨hE, hsp, hsq⟩ := hmove
    have hs'p : s' (vis p) = false := by simp [ha, hE, hsp, hsq]
    have hs'q : s' (vis q) = true := by simp [hb, hE, hsp, hsq]
    have hinc : lyapunovPotential vis s' = lyapunovPotential vis s + 1 := by
      rw [hsplit s', hsplit s, hsame, hpq, hsp, hsq, hs'p, hs'q]
      simp only [Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, add_zero, zero_add]
      omega
    exact ⟨by omega, fun heq => by omega⟩
  · have hsame_p : s' (vis p) = s (vis p) := by
      rw [ha]
      cases E <;> cases h1 : s (vis p) <;> cases h2 : s (vis q) <;> simp_all
    have hsame_q : s' (vis q) = s (vis q) := by
      rw [hb]
      cases E <;> cases h1 : s (vis p) <;> cases h2 : s (vis q) <;> simp_all
    have hall : ∀ z, s' (vis z) = s (vis z) := by
      intro z
      by_cases hzp : z = p
      · exact hzp ▸ hsame_p
      · by_cases hzq : z = q
        · exact hzq ▸ hsame_q
        · exact hrest z hzp hzq
    have heq_pot : lyapunovPotential vis s' = lyapunovPotential vis s := by
      dsimp only [lyapunovPotential]
      exact Finset.sum_congr rfl fun z _ => by rw [hall z]
    refine ⟨heq_pot.symm.le, fun _ => ⟨hall, fun hE hsp => ?_⟩⟩
    cases hsq : s (vis q)
    · exact False.elim (hmove ⟨hE, hsp, hsq⟩)
    · rfl

private theorem finSubOne_lt {m : ℕ} (t : Fin (m - 1)) : t.val < m :=
  lt_of_lt_of_le t.isLt (Nat.sub_le m 1)

private theorem finSubOne_succ_lt {m : ℕ} (t : Fin (m - 1)) : t.val + 1 < m := by
  have ht := t.isLt
  omega

private def reachInLocal {V : Type*} (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, reachInLocal R k u w ∧ (w = v ∨ R w v)

private theorem reachInLocal_add {V : Type*} {R : V → V → Prop} {k₁ k₂ : ℕ} {u v : V} :
    reachInLocal R (k₁ + k₂) u v ↔ ∃ w, reachInLocal R k₁ u w ∧ reachInLocal R k₂ w v := by
  induction k₂ generalizing v with
  | zero =>
    simp only [Nat.add_zero, reachInLocal]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨_, hw, hwv⟩ => hwv ▸ hw⟩
  | succ k₂ ih =>
    constructor
    · rintro ⟨z, hz, hzv⟩
      obtain ⟨w, huw, hwz⟩ := ih.1 hz
      exact ⟨w, huw, ⟨z, hwz, hzv⟩⟩
    · rintro ⟨w, huw, ⟨z, hwz, hzv⟩⟩
      exact ⟨z, ih.2 ⟨w, huw, hwz⟩, hzv⟩

private theorem exists_injective_reachInLocal_of_reflTransGen {V : Type*} {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ M : ℕ, ∃ f : Fin (M + 1) → V,
      Function.Injective f ∧ f 0 = u ∧ f (Fin.last M) = v ∧
        (∀ q : Fin M, R (f q.castSucc) (f q.succ)) ∧ reachInLocal R M u v := by
  have hex : ∃ k, reachInLocal R k u v := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, hk, Or.inr hbc⟩
  classical
  let M := Nat.find hex
  have hM : reachInLocal R M u v := Nat.find_spec hex
  have hverts : ∀ d : ℕ, ∀ {a c : V}, reachInLocal R d a c →
      ∃ f : Fin (d + 1) → V, f 0 = a ∧ f (Fin.last d) = c ∧
        ∀ q : Fin d, f q.castSucc = f q.succ ∨ R (f q.castSucc) (f q.succ) := by
    intro d
    induction d with
    | zero =>
      intro a c hd
      exact ⟨fun _ => a, rfl, hd, fun q => q.elim0⟩
    | succ d ih =>
      intro a c hd
      obtain ⟨w, haw, hwc⟩ := hd
      obtain ⟨f, hf0, hfl, hfstep⟩ := ih haw
      refine ⟨Fin.snoc f c, by simp [hf0], by simp, fun q => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) q
      · simpa [hfl] using hwc
      · rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hfstep j
  obtain ⟨f, hf0, hfl, hfstep⟩ := hverts M hM
  have hinj : Function.Injective f := by
    have hno : ∀ {i₁ i₂ : Fin (M + 1)}, f i₁ = f i₂ → i₁ < i₂ → False := by
      intro i₁ i₂ hfeq hlt
      have hseg : ∀ (d : ℕ) (a c : Fin (M + 1)), c.val = a.val + d →
          reachInLocal R d (f a) (f c) := by
        intro d
        induction d with
        | zero =>
          intro a c hd
          have : a = c := Fin.ext (by omega)
          rw [this]; rfl
        | succ d ihd =>
          intro a c hd
          let prev : Fin (M + 1) := ⟨a.val + d, by omega⟩
          have hprev := ihd a prev rfl
          have hstep := hfstep ⟨a.val + d, by omega⟩
          have heq1 : (⟨a.val + d, by omega⟩ : Fin M).castSucc = prev := Fin.ext rfl
          have heq2 : (⟨a.val + d, by omega⟩ : Fin M).succ = c :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          rw [heq1, heq2] at hstep
          exact ⟨f prev, hprev, hstep⟩
      have h1 := hseg i₁.val 0 i₁ (by simp)
      have h2 := hseg (M - i₂.val) i₂ (Fin.last M) (by
        simp only [Fin.val_last]
        have : i₂.val ≤ M := Nat.le_of_lt_succ i₂.isLt
        omega)
      rw [hf0] at h1
      rw [hfl, ← hfeq] at h2
      have hshort : reachInLocal R (i₁.val + (M - i₂.val)) u v :=
        reachInLocal_add.2 ⟨f i₁, h1, h2⟩
      have hlt_M : i₁.val + (M - i₂.val) < M := by
        have : i₁.val < i₂.val := hlt
        have : i₂.val ≤ M := Nat.le_of_lt_succ i₂.isLt
        omega
      exact absurd hshort (Nat.find_min hex hlt_M)
    intro i₁ i₂ hfeq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hno hfeq hlt)
    · rfl
    · exact False.elim (hno hfeq.symm hgt)
  refine ⟨M, f, hinj, hf0, hfl, fun q => ?_, hM⟩
  rcases hfstep q with heq | hrel
  · exact absurd (Fin.ext_iff.1 (hinj heq)) (by simp)
  · exact hrel

private theorem compileDirSwitchingNetwork_aux {n : ℕ} (N : Monotone.MonotoneSwitchingNetwork n) :
    ∃ C : ComparatorCircuit n,
      C.Computes N.evalDir ∧
      C.size ≤ N.size ^ 3 * (1 + N.size + 4 * N.size ^ 3 * (n + 1)) ∧
      C.wires ≤ N.size ^ 2 + N.size ^ 3 * (1 + 2 * N.size ^ 3 * (n + 1)) := by
  let S := N.size
  have hS : 0 < S := N.start.pos
  let allLabs : List (Option (Fin n)) := none :: (List.finRange n).map some
  let steps : List (Fin (S - 1) × Fin S × Fin S × Option (Fin n)) :=
    (List.finRange (S - 1)).flatMap fun t =>
      (List.finRange S).flatMap fun u =>
        (List.finRange S).flatMap fun v =>
          (allLabs.filter fun lab =>
            decide ((⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges)).map
            fun lab => (t, u, v, lab)
  let K := steps.length
  have hK_le : K ≤ S ^ 3 * (n + 1) := by
    have hall_len : allLabs.length = n + 1 := by simp [allLabs]
    have hK_bound : K ≤ (S - 1) * (S * (S * (n + 1))) := by
      dsimp only [K, steps]
      have h1 : ∀ (l : List (Fin (S - 1))),
          (l.flatMap fun t => (List.finRange S).flatMap fun u =>
            (List.finRange S).flatMap fun v =>
              (allLabs.filter fun lab =>
                decide ((⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges)).map
                fun lab => (t, u, v, lab)).length ≤ l.length * (S * (S * (n + 1))) := by
        intro l
        induction l with
        | nil => simp
        | cons t rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have h2 : ∀ (lu : List (Fin S)),
              (lu.flatMap fun u => (List.finRange S).flatMap fun v =>
                (allLabs.filter fun lab =>
                  decide ((⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges)).map
                  fun lab => (t, u, v, lab)).length ≤ lu.length * (S * (n + 1)) := by
            intro lu
            induction lu with
            | nil => simp
            | cons u urest ihu =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons]
              have h3 : ∀ (lv : List (Fin S)),
                  (lv.flatMap fun v =>
                    (allLabs.filter fun lab =>
                      decide ((⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges)).map
                      fun lab => (t, u, v, lab)).length ≤ lv.length * (n + 1) := by
                intro lv
                induction lv with
                | nil => simp
                | cons v vrest ihv =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map,
                    List.length_cons]
                  have hflt : (allLabs.filter fun lab => decide
                      ((⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges)).length ≤
                      n + 1 := (List.length_filter_le _ _).trans_eq hall_len
                  nlinarith
              have hv := h3 (List.finRange S)
              simp only [List.length_finRange] at hv
              nlinarith
          have hu := h2 (List.finRange S)
          simp only [List.length_finRange] at hu
          nlinarith
      simpa using h1 (List.finRange (S - 1))
    have hsub : S - 1 ≤ S := Nat.sub_le S 1
    calc K ≤ (S - 1) * (S * (S * (n + 1))) := hK_bound
      _ ≤ S * (S * (S * (n + 1))) := Nat.mul_le_mul_right _ hsub
      _ = S ^ 3 * (n + 1) := by ring
  let M := 1 + 2 * K
  have hM_pos : 0 < M := by dsimp only [M]; omega
  let W := S * S + S ^ 3 * M
  let vis (p : Fin S × Fin S) : Fin W :=
    ⟨(finProdFinEquiv p).val, by have := (finProdFinEquiv p).isLt; dsimp only [W]; omega⟩
  have hvis_inj : Function.Injective vis := by
    intro p₁ p₂ h
    have hv : (vis p₁).val = (vis p₂).val := congrArg Fin.val h
    exact finProdFinEquiv.injective (Fin.ext hv)
  let srcWire (r : Fin (S ^ 3)) : Fin W :=
    ⟨S * S + r.val * M, by
      have hr := r.isLt
      have : r.val * M + M ≤ S ^ 3 * M := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr)
      dsimp only [W]
      omega⟩
  let xWire (r : Fin (S ^ 3)) (j : Fin K) : Fin W :=
    ⟨S * S + r.val * M + 1 + 2 * j.val, by
      have hr := r.isLt; have hj := j.isLt
      have : (r.val + 1) * M ≤ S ^ 3 * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr)
      rw [Nat.add_mul, one_mul] at this
      dsimp only [W, M] at this ⊢
      omega⟩
  let nWire (r : Fin (S ^ 3)) (j : Fin K) : Fin W :=
    ⟨S * S + r.val * M + 1 + 2 * j.val + 1, by
      have hr := r.isLt; have hj := j.isLt
      have : (r.val + 1) * M ≤ S ^ 3 * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr)
      rw [Nat.add_mul, one_mul] at this
      dsimp only [W, M] at this ⊢
      omega⟩
  let posInitOfLab : Option (Fin n) → WireInit n
    | none => .const true
    | some i => .pos i
  let negInitOfLab : Option (Fin n) → WireInit n
    | none => .const false
    | some i => .neg i
  let initFn (w : Fin W) : WireInit n :=
    if hw : w.val < S * S then
      let p := finProdFinEquiv.symm ⟨w.val, hw⟩
      if p.1.val = 0 ∧ p.2 = N.start then .const true else .const false
    else
      let off := (w.val - S * S) % M
      if hoff : off = 0 then .const true
      else
        have hoff_lt : off < 1 + 2 * K := Nat.mod_lt _ hM_pos
        let j : Fin K := ⟨(off - 1) / 2, by omega⟩
        let lab := (steps[j]).2.2.2
        if (off - 1) % 2 = 0 then posInitOfLab lab else negInitOfLab lab
  let startP : Fin S × Fin S := (⟨0, hS⟩, N.start)
  let outP : Fin S × Fin S := (⟨S - 1, Nat.sub_lt hS zero_lt_one⟩, N.target)
  let replenishGate (r : Fin (S ^ 3)) : ComparatorGate W :=
    ⟨srcWire r, vis startP, fun h => by
      have hv := congrArg Fin.val h
      have hlt := (finProdFinEquiv startP).isLt
      dsimp only [srcWire, vis] at hv
      omega⟩
  let targetGate (t : Fin (S - 1)) : ComparatorGate W :=
    ⟨vis (⟨t.val, finSubOne_lt t⟩, N.target),
     vis (⟨t.val + 1, finSubOne_succ_lt t⟩, N.target),
      fun h => by have := congrArg (fun p => p.1.val) (hvis_inj h); dsimp only at this; omega⟩
  let edgeGates (r : Fin (S ^ 3)) (j : Fin K) : List (ComparatorGate W) :=
    let step := steps[j]
    let a := vis (⟨step.1.val, finSubOne_lt step.1⟩, step.2.1)
    let b := vis (⟨step.1.val + 1, finSubOne_succ_lt step.1⟩, step.2.2.1)
    gatedCompare a b (xWire r j) (nWire r j)
      (fun h => by have := congrArg (fun p => p.1.val) (hvis_inj h); dsimp only at this; omega)
      (fun h => by
        have hv := congrArg Fin.val h
        have hlt := (finProdFinEquiv (⟨step.1.val, finSubOne_lt step.1⟩, step.2.1)).isLt
        dsimp only [a, vis, xWire] at hv
        omega)
      (fun h => by have hv := congrArg Fin.val h; dsimp only [xWire, nWire] at hv; omega)
  let roundGates (r : Fin (S ^ 3)) : List (ComparatorGate W) :=
    replenishGate r :: (List.finRange (S - 1)).map targetGate ++
      (List.finRange K).flatMap (edgeGates r)
  let allGates : List (ComparatorGate W) := (List.finRange (S ^ 3)).flatMap roundGates
  let C : ComparatorCircuit n :=
    { wires := W, init := initFn, gates := allGates, out := vis outP }
  have hround_len (r : Fin (S ^ 3)) : (roundGates r).length = 1 + (S - 1) + 4 * K := by
    have hfl : ∀ l : List (Fin K), (l.flatMap (edgeGates r)).length = 4 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons j rest ih =>
        rw [List.flatMap_cons, List.length_append, ih]
        have he4 : (edgeGates r j).length = 4 := rfl
        rw [he4, List.length_cons]
        ring
    simp only [roundGates, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange, hfl]
    omega
  have hsize_le : C.size ≤ S ^ 3 * (1 + S + 4 * S ^ 3 * (n + 1)) := by
    have hall_len : allGates.length = S ^ 3 * (1 + (S - 1) + 4 * K) := by
      have hfl : ∀ l : List (Fin (S ^ 3)),
          (l.flatMap roundGates).length = l.length * (1 + (S - 1) + 4 * K) := by
        intro l
        induction l with
        | nil => simp
        | cons r rest ih =>
          simp only [List.flatMap_cons, List.length_append, hround_len, ih, List.length_cons]
          ring
      simpa [allGates] using hfl (List.finRange (S ^ 3))
    dsimp only [ComparatorCircuit.size, C]
    rw [hall_len]
    refine Nat.mul_le_mul_left (S ^ 3) ?_
    have : S - 1 ≤ S := Nat.sub_le S 1
    nlinarith
  have hwires_le : C.wires ≤ S ^ 2 + S ^ 3 * (1 + 2 * S ^ 3 * (n + 1)) := by
    dsimp only [C, W, M]
    rw [← sq S, Nat.mul_assoc 2 (S ^ 3) (n + 1)]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left (S ^ 3) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hK_le) 1)) (S ^ 2)
  refine ⟨C, fun x => ?_, hsize_le, hwires_le⟩
  let s₀ : Fin W → Bool := fun w => (initFn w).eval x
  have hs₀_vis (p : Fin S × Fin S) : s₀ (vis p) = decide (p = startP) := by
    have hw : (vis p).val < S * S := (finProdFinEquiv p).isLt
    have hsymm : finProdFinEquiv.symm ⟨(vis p).val, hw⟩ = p := finProdFinEquiv.symm_apply_apply p
    dsimp only [s₀, initFn]
    rw [dite_eq_left hw, hsymm]
    by_cases hp : p.1.val = 0 ∧ p.2 = N.start
    · have hpeq : p = startP := Prod.ext (Fin.ext hp.1) hp.2
      rw [ite_eq_left hp, decide_eq_true hpeq]
      rfl
    · have hpne : p ≠ startP := fun h => hp ⟨by rw [h], by rw [h]⟩
      rw [ite_eq_right hp, decide_eq_false hpne]
      rfl
  have hs₀_src (r : Fin (S ^ 3)) : s₀ (srcWire r) = true := by
    have hw : ¬ (srcWire r).val < S * S := by dsimp only [srcWire]; omega
    have hoff : ((srcWire r).val - S * S) % M = 0 := by
      dsimp only [srcWire]
      rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]
    dsimp only [s₀, initFn]
    rw [dite_eq_right hw, dite_eq_left hoff]
    rfl
  have hs₀_edgeWire (r : Fin (S ^ 3)) (j : Fin K) (bit : Bool) (w : Fin W)
      (hw_val : w.val = S * S + r.val * M + 1 + 2 * j.val + bit.toNat) :
      s₀ w = if bit then
        !((⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
          Monotone.MonotoneSwitchingEdge S n).active x)
      else
        (⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
          Monotone.MonotoneSwitchingEdge S n).active x := by
    have hw : ¬ w.val < S * S := by omega
    have hj_lt : 1 + 2 * j.val + bit.toNat < M := by
      have := j.isLt; cases bit <;> dsimp only [M, Bool.toNat_false, Bool.toNat_true] <;> omega
    have hoff : (w.val - S * S) % M = 1 + 2 * j.val + bit.toNat := by
      have hsub : w.val - S * S = (1 + 2 * j.val + bit.toNat) + r.val * M := by omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
    have hnz : (w.val - S * S) % M ≠ 0 := by rw [hoff]; omega
    dsimp only [s₀, initFn]
    rw [dite_eq_right hw, dite_eq_right hnz]
    have hj_eq : (⟨((w.val - S * S) % M - 1) / 2,
        by have := Nat.mod_lt (w.val - S * S) hM_pos; dsimp only [M] at this; omega⟩ :
        Fin K) = j := by
      apply Fin.ext
      dsimp only
      rw [hoff]
      cases bit <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    cases bit
    · have hpar : ((w.val - S * S) % M - 1) % 2 = 0 := by
        rw [hoff]; simp only [Bool.toNat_false]; omega
      rw [ite_eq_left hpar, hj_eq]
      cases (steps[j]).2.2.2 <;> rfl
    · have hpar : ¬ ((w.val - S * S) % M - 1) % 2 = 0 := by
        rw [hoff]; simp only [Bool.toNat_true]; omega
      rw [ite_eq_right hpar, hj_eq]
      cases (steps[j]).2.2.2 <;> rfl
  have hs₀_x (r : Fin (S ^ 3)) (j : Fin K) :
      s₀ (xWire r j) = (⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
        Monotone.MonotoneSwitchingEdge S n).active x :=
    hs₀_edgeWire r j false (xWire r j) rfl
  have hs₀_n (r : Fin (S ^ 3)) (j : Fin K) :
      s₀ (nWire r j) = !((⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
        Monotone.MonotoneSwitchingEdge S n).active x) :=
    hs₀_edgeWire r j true (nWire r j) rfl
  have hround_below (r : Fin (S ^ 3)) :
      ∀ g ∈ roundGates r, g.first.val < S * S + (r.val + 1) * M ∧
        g.second.val < S * S + (r.val + 1) * M := by
    intro g hg
    simp only [roundGates, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hg
    rw [Nat.add_mul, one_mul]
    let rM := r.val * M
    change g.first.val < S * S + (rM + M) ∧ g.second.val < S * S + (rM + M)
    rcases hg with rfl | ⟨t, -, rfl⟩ | ⟨j, -, hge⟩
    · have := (finProdFinEquiv startP).isLt
      have hsrc : (srcWire r).val = S * S + rM := rfl
      dsimp only [replenishGate]
      rw [hsrc]
      dsimp only [vis]
      exact ⟨by omega, by omega⟩
    · exact ⟨lt_of_lt_of_le (finProdFinEquiv _).isLt (Nat.le_add_right _ _),
        lt_of_lt_of_le (finProdFinEquiv _).isLt (Nat.le_add_right _ _)⟩
    · simp only [edgeGates, gatedCompare, List.mem_cons, List.not_mem_nil, or_false] at hge
      have ha_lt : (vis (⟨(steps[j]).1.val, finSubOne_lt (steps[j]).1⟩, (steps[j]).2.1)).val <
          S * S + (rM + M) :=
        lt_of_lt_of_le (finProdFinEquiv _).isLt (Nat.le_add_right _ _)
      have hb_lt : (vis (⟨(steps[j]).1.val + 1, finSubOne_succ_lt (steps[j]).1⟩,
          (steps[j]).2.2.1)).val < S * S + (rM + M) :=
        lt_of_lt_of_le (finProdFinEquiv _).isLt (Nat.le_add_right _ _)
      have hj_lt := j.isLt
      have hx_lt : (xWire r j).val < S * S + (rM + M) := by
        have hx_eq : (xWire r j).val = S * S + rM + 1 + 2 * j.val := rfl
        have hM_eq : M = 1 + 2 * K := rfl
        rw [hx_eq, hM_eq]
        omega
      have hn_lt : (nWire r j).val < S * S + (rM + M) := by
        have hn_eq : (nWire r j).val = S * S + rM + 1 + 2 * j.val + 1 := rfl
        have hM_eq : M = 1 + 2 * K := rfl
        rw [hn_eq, hM_eq]
        omega
      rcases hge with rfl | rfl | rfl | rfl
      · exact ⟨ha_lt, hx_lt⟩
      · exact ⟨ha_lt, hb_lt⟩
      · exact ⟨hx_lt, hn_lt⟩
      · exact ⟨hx_lt, ha_lt⟩
  have hsteps_mem (j : Fin K) :
      (⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
        Monotone.MonotoneSwitchingEdge S n) ∈ N.edges := by
    have hj_mem : steps[j] ∈ steps := List.getElem_mem _
    simp only [steps, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hj_mem
    rcases hj_mem with ⟨_, -, _, -, _, -, ⟨_, ⟨-, hedge⟩, heq⟩⟩
    rw [← heq]
    exact hedge
  have hmem_steps {t : Fin (S - 1)} {u v : Fin S} {lab : Option (Fin n)}
      (hedge : (⟨u, v, lab⟩ : Monotone.MonotoneSwitchingEdge S n) ∈ N.edges) :
      ∃ j : Fin K, steps[j] = (t, u, v, lab) := by
    have hlab_mem : lab ∈ allLabs := by
      cases lab with
      | none => exact List.mem_cons_self
      | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have hmem : (t, u, v, lab) ∈ steps := by
      simp only [steps, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨t, List.mem_finRange t, u, List.mem_finRange u, v, List.mem_finRange v,
        lab, ⟨hlab_mem, hedge⟩, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hidx⟩, hget⟩
  -- Round step lemma: soundness, Lyapunov monotonicity, stabilization closure, and outP persistence
  let ValidState (s : Fin W → Bool) : Prop :=
    ∀ p : Fin S × Fin S, s (vis p) = true → Relation.ReflTransGen (N.dirAdj x) N.start p.2
  have hround_prop (r : Fin (S ^ 3)) (s : Fin W → Bool)
      (hfresh : ∀ w : Fin W, S * S + r.val * M ≤ w.val → s w = s₀ w)
      (hval : ValidState s) :
      let s' := evalGates (roundGates r) s
      ValidState s' ∧
      lyapunovPotential vis s ≤ lyapunovPotential vis s' ∧
      (s (vis outP) = true → s' (vis outP) = true) ∧
      (lyapunovPotential vis s' = lyapunovPotential vis s →
        s (vis startP) = true ∧
        (∀ t : Fin (S - 1), s (vis (⟨t.val, finSubOne_lt t⟩, N.target)) = true →
          s (vis (⟨t.val + 1, finSubOne_succ_lt t⟩, N.target)) = true) ∧
        (∀ (t : Fin (S - 1)) {u v : Fin S}, N.dirAdj x u v →
          s (vis (⟨t.val, finSubOne_lt t⟩, u)) = true →
          s (vis (⟨t.val + 1, finSubOne_succ_lt t⟩, v)) = true)) := by
    let rBase := S * S + r.val * M
    have hfresh_base : ∀ w : Fin W, rBase ≤ w.val → s w = s₀ w := hfresh
    -- 1. Replenish step
    set s₁ := (replenishGate r).apply s with hs₁_def
    have hsrc_true : s (srcWire r) = true := by
      rw [hfresh_base (srcWire r) (le_rfl), hs₀_src r]
    have hs₁_start : s₁ (vis startP) = true := by
      rw [hs₁_def]
      change (replenishGate r).apply s (replenishGate r).second = true
      rw [ComparatorGate.apply_second]
      simp [replenishGate, hsrc_true]
    have hs₁_vis_other (p : Fin S × Fin S) (hp : p ≠ startP) : s₁ (vis p) = s (vis p) := by
      rw [hs₁_def]
      refine ComparatorGate.apply_of_ne (replenishGate r) s ?_ (fun h => hp (hvis_inj h))
      intro h
      have hv := congrArg Fin.val h
      have := (finProdFinEquiv p).isLt
      dsimp only [replenishGate, srcWire, vis] at hv
      omega
    have hs₁_above (w : Fin W) (hw : rBase + 1 ≤ w.val) : s₁ w = s₀ w := by
      have hne1 : w ≠ (replenishGate r).first := by
        intro h
        have hv : w.val = rBase := congrArg Fin.val h
        omega
      have hne2 : w ≠ (replenishGate r).second := by
        intro h
        have hv := congrArg Fin.val h
        have hlt := (finProdFinEquiv startP).isLt
        dsimp only [replenishGate, vis] at hv
        have hrB : S * S ≤ rBase := Nat.le_add_right _ _
        omega
      rw [hs₁_def, ComparatorGate.apply_of_ne (replenishGate r) s hne1 hne2]
      exact hfresh_base w (by omega)
    have hval₁ : ValidState s₁ := by
      intro p hp_true
      by_cases hp : p = startP
      · subst hp; exact .refl
      · rw [hs₁_vis_other p hp] at hp_true; exact hval p hp_true
    have hpot₁ : lyapunovPotential vis s ≤ lyapunovPotential vis s₁ ∧
        (lyapunovPotential vis s₁ = lyapunovPotential vis s →
          s (vis startP) = true ∧ ∀ p, s₁ (vis p) = s (vis p)) := by
      let singleSet : Finset (Fin S × Fin S) := {startP}
      have hsp (st : Fin W → Bool) : lyapunovPotential vis st =
          (∑ p ∈ Finset.univ \ singleSet, (p.1.val + 1) * (st (vis p)).toNat) +
          (st (vis startP)).toNat := by
        dsimp only [lyapunovPotential]
        rw [← Finset.sum_sdiff (Finset.subset_univ singleSet), Finset.sum_singleton]
        have h0 : startP.1.val + 1 = 1 := rfl
        rw [h0, one_mul, add_comm]
      have hsame_rest : ∑ p ∈ Finset.univ \ singleSet, (p.1.val + 1) * (s₁ (vis p)).toNat =
          ∑ p ∈ Finset.univ \ singleSet, (p.1.val + 1) * (s (vis p)).toNat := by
        refine Finset.sum_congr rfl fun p hp => ?_
        simp only [Finset.mem_sdiff, Finset.mem_singleton, singleSet] at hp
        rw [hs₁_vis_other p hp.2]
      cases hst : s (vis startP)
      · rw [hsp s₁, hsp s, hsame_rest, hs₁_start, hst]
        simp only [Bool.toNat_true, Bool.toNat_false, add_zero]
        exact ⟨by omega, fun heq => by omega⟩
      · have hall : ∀ p, s₁ (vis p) = s (vis p) := by
          intro p
          by_cases hp : p = startP
          · subst hp; rw [hs₁_start, hst]
          · exact hs₁_vis_other p hp
        have heq_pot : lyapunovPotential vis s₁ = lyapunovPotential vis s :=
          Finset.sum_congr rfl fun p _ => by rw [hall p]
        exact ⟨heq_pot.symm.le, fun _ => ⟨rfl, hall⟩⟩
    have hout₁ : s (vis outP) = true → s₁ (vis outP) = true := by
      intro ho
      by_cases hp : outP = startP
      · exact hp ▸ hs₁_start
      · rwa [hs₁_vis_other outP hp]
    -- 2. Target propagation steps
    have htarget_loop : ∀ (lt : List (Fin (S - 1))) (st : Fin W → Bool),
        ValidState st →
        (∀ w : Fin W, rBase + 1 ≤ w.val → st w = s₀ w) →
        let st' := evalGates (lt.map targetGate) st
        ValidState st' ∧
        lyapunovPotential vis st ≤ lyapunovPotential vis st' ∧
        (st (vis outP) = true → st' (vis outP) = true) ∧
        (∀ w : Fin W, rBase + 1 ≤ w.val → st' w = s₀ w) ∧
        (lyapunovPotential vis st' = lyapunovPotential vis st →
          (∀ p, st' (vis p) = st (vis p)) ∧
          ∀ t ∈ lt, st (vis (⟨t.val, finSubOne_lt t⟩, N.target)) = true →
            st (vis (⟨t.val + 1, finSubOne_succ_lt t⟩, N.target)) = true) := by
      intro lt
      induction lt with
      | nil =>
        intro st hv hf
        exact ⟨hv, le_rfl, id, hf, fun _ => ⟨fun _ => rfl, fun _ hm => by cases hm⟩⟩
      | cons t rest ih =>
        intro st hv hf
        let p : Fin S × Fin S := (⟨t.val, finSubOne_lt t⟩, N.target)
        let q : Fin S × Fin S := (⟨t.val + 1, finSubOne_succ_lt t⟩, N.target)
        set st_mid := (targetGate t).apply st with hst_mid_def
        have hstep_pot := lyapunovPotential_step_push vis (p := p) (q := q)
          (s := st) (s' := st_mid) (E := true)
          rfl
          (by
            rw [hst_mid_def]
            change (targetGate t).apply st (targetGate t).first = _
            rw [ComparatorGate.apply_first]; rfl)
          (by
            rw [hst_mid_def]
            change (targetGate t).apply st (targetGate t).second = _
            rw [ComparatorGate.apply_second]; rfl)
          (fun z hzp hzq => by
            rw [hst_mid_def]
            exact ComparatorGate.apply_of_ne (targetGate t) st
              (fun h => hzp (hvis_inj h)) (fun h => hzq (hvis_inj h)))
        have hv_mid : ValidState st_mid := by
          intro z hz
          by_cases hzp : z = p
          · subst hzp
            rw [hst_mid_def] at hz
            change (targetGate t).apply st (targetGate t).first = true at hz
            rw [ComparatorGate.apply_first, Bool.and_eq_true] at hz
            exact hv p hz.1
          · by_cases hzq : z = q
            · subst hzq
              rw [hst_mid_def] at hz
              change (targetGate t).apply st (targetGate t).second = true at hz
              rw [ComparatorGate.apply_second, Bool.or_eq_true] at hz
              rcases hz with h1 | h2
              · exact hv p h1
              · exact hv q h2
            · rw [hst_mid_def, ComparatorGate.apply_of_ne (targetGate t) st
                (fun h => hzp (hvis_inj h)) (fun h => hzq (hvis_inj h))] at hz
              exact hv z hz
        have hf_mid : ∀ w : Fin W, rBase + 1 ≤ w.val → st_mid w = s₀ w := by
          intro w hw
          have hrB : S * S ≤ rBase := Nat.le_add_right _ _
          have h1 := (finProdFinEquiv p).isLt
          have h2 := (finProdFinEquiv q).isLt
          rw [hst_mid_def, ComparatorGate.apply_of_ne (targetGate t) st
            (fun h => by
              have hv' := congrArg Fin.val h; dsimp only [targetGate, vis] at hv'; omega)
            (fun h => by
              have hv' := congrArg Fin.val h; dsimp only [targetGate, vis] at hv'; omega)]
          exact hf w hw
        have hout_mid : st (vis outP) = true → st_mid (vis outP) = true := by
          intro ho
          have hne_p : outP ≠ p := by
            intro h; have := congrArg (fun u => u.1.val) h; dsimp only [outP, p] at this
            have := t.isLt; omega
          by_cases hzq : outP = q
          · rw [hzq] at ho ⊢
            rw [hst_mid_def]
            change (targetGate t).apply st (targetGate t).second = true
            rw [ComparatorGate.apply_second]
            change (st (vis p) || st (vis q)) = true
            simp [ho]
          · rw [hst_mid_def, ComparatorGate.apply_of_ne (targetGate t) st
              (fun h => hne_p (hvis_inj h)) (fun h => hzq (hvis_inj h))]
            exact ho
        obtain ⟨hv_end, hpot_rest, hout_end, hf_end, heq_rest⟩ := ih st_mid hv_mid hf_mid
        dsimp only [List.map_cons, evalGates]
        refine ⟨hv_end, hstep_pot.1.trans hpot_rest, fun ho => hout_end (hout_mid ho), hf_end,
          fun heq => ?_⟩
        have heq1 : lyapunovPotential vis st_mid = lyapunovPotential vis st :=
          le_antisymm (hpot_rest.trans_eq heq) hstep_pot.1
        have heq2 : lyapunovPotential vis (evalGates (rest.map targetGate) st_mid) =
            lyapunovPotential vis st_mid :=
          le_antisymm (heq.le.trans hstep_pot.1) hpot_rest
        obtain ⟨hall_mid, hpush_t⟩ := hstep_pot.2 heq1
        obtain ⟨hall_end, hpush_rest⟩ := heq_rest heq2
        refine ⟨fun z => (hall_end z).trans (hall_mid z), fun t' ht' => ?_⟩
        rcases List.mem_cons.mp ht' with rfl | hmem
        · exact hpush_t rfl
        · intro hst_t'
          rw [← hall_mid] at hst_t'
          rw [← hall_mid]
          exact hpush_rest t' hmem hst_t'
    -- 3. Edge propagation steps
    have hedge_loop : ∀ (lj : List (Fin K)) (B : ℕ) (st : Fin W → Bool),
        (∀ j ∈ lj, B ≤ rBase + 1 + 2 * j.val) →
        lj.Pairwise (fun a b => a.val < b.val) →
        ValidState st →
        (∀ w : Fin W, B ≤ w.val → st w = s₀ w) →
        let st' := evalGates (lj.flatMap (edgeGates r)) st
        ValidState st' ∧
        lyapunovPotential vis st ≤ lyapunovPotential vis st' ∧
        (st (vis outP) = true → st' (vis outP) = true) ∧
        (lyapunovPotential vis st' = lyapunovPotential vis st →
          (∀ p, st' (vis p) = st (vis p)) ∧
          ∀ j ∈ lj,
            ((⟨(steps[j]).2.1, (steps[j]).2.2.1, (steps[j]).2.2.2⟩ :
              Monotone.MonotoneSwitchingEdge S n).active x = true →
              st (vis (⟨(steps[j]).1.val, finSubOne_lt (steps[j]).1⟩, (steps[j]).2.1)) =
                true →
              st (vis (⟨(steps[j]).1.val + 1, finSubOne_succ_lt (steps[j]).1⟩,
                (steps[j]).2.2.1)) = true)) := by
      intro lj
      induction lj with
      | nil =>
        intro _ st _ _ hv _
        exact ⟨hv, le_rfl, id, fun _ => ⟨fun _ => rfl, fun _ hm => by cases hm⟩⟩
      | cons j rest ih =>
        intro B st hB hpw hv hf
        rw [List.pairwise_cons] at hpw
        obtain ⟨hj_lt_rest, hpw_rest⟩ := hpw
        let step := steps[j]
        let p : Fin S × Fin S := (⟨step.1.val, finSubOne_lt step.1⟩, step.2.1)
        let q : Fin S × Fin S := (⟨step.1.val + 1, finSubOne_succ_lt step.1⟩, step.2.2.1)
        let e : Monotone.MonotoneSwitchingEdge S n := ⟨step.2.1, step.2.2.1, step.2.2.2⟩
        let E := e.active x
        have hB_j : B ≤ rBase + 1 + 2 * j.val := hB j List.mem_cons_self
        have hxw_val : (xWire r j).val = rBase + 1 + 2 * j.val := rfl
        have hnw_val : (nWire r j).val = rBase + 1 + 2 * j.val + 1 := rfl
        have hxw : st (xWire r j) = E := by
          rw [hf (xWire r j) (by rw [hxw_val]; omega), hs₀_x r j]
        have hnw : st (nWire r j) = !E := by
          rw [hf (nWire r j) (by rw [hnw_val]; omega), hs₀_n r j]
        have hrB : S * S ≤ rBase := Nat.le_add_right _ _
        have hgc := evalGates_gatedCompare
          (a := vis p) (b := vis q) (xw := xWire r j) (nw := nWire r j)
          (fun h => by
            have := congrArg (fun u => u.1.val) (hvis_inj h); dsimp only [p, q] at this; omega)
          (fun h => by
            have hv' := congrArg Fin.val h; have := (finProdFinEquiv p).isLt
            rw [hxw_val] at hv'; dsimp only [vis] at hv'; omega)
          (fun h => by have hv' := congrArg Fin.val h; rw [hxw_val, hnw_val] at hv'; omega)
          (fun h => by
            have hv' := congrArg Fin.val h; have := (finProdFinEquiv p).isLt
            rw [hnw_val] at hv'; dsimp only [vis] at hv'; omega)
          (fun h => by
            have hv' := congrArg Fin.val h; have := (finProdFinEquiv q).isLt
            rw [hxw_val] at hv'; dsimp only [vis] at hv'; omega)
          (fun h => by
            have hv' := congrArg Fin.val h; have := (finProdFinEquiv q).isLt
            rw [hnw_val] at hv'; dsimp only [vis] at hv'; omega)
          st hxw hnw
        set st_mid := evalGates (edgeGates r j) st
        have hst_mid_Rest (z : Fin S × Fin S) (hzp : z ≠ p) (hzq : z ≠ q) :
            st_mid (vis z) = st (vis z) := by
          have hz_lt := (finProdFinEquiv z).isLt
          exact hgc.2.2 (vis z) (fun h => hzp (hvis_inj h)) (fun h => hzq (hvis_inj h))
            (fun h => by
              have hv' := congrArg Fin.val h; rw [hxw_val] at hv'; dsimp only [vis] at hv'; omega)
            (fun h => by
              have hv' := congrArg Fin.val h; rw [hnw_val] at hv'; dsimp only [vis] at hv'; omega)
        have hstep_pot := lyapunovPotential_step_push vis (p := p) (q := q) (E := E)
          rfl hgc.1 hgc.2.1 hst_mid_Rest
        have hv_mid : ValidState st_mid := by
          intro z hz
          by_cases hzp : z = p
          · subst hzp
            rw [show st_mid (vis p) = _ from hgc.1] at hz
            cases hE : E <;> simp only [hE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hz
            · exact hv p hz
            · exact hv p hz.1
          · by_cases hzq : z = q
            · subst hzq
              rw [show st_mid (vis q) = _ from hgc.2.1] at hz
              cases hE : E <;> simp only [hE, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hz
              · exact hv q hz
              · rcases hz with h1 | h2
                · exact (hv p h1).tail ⟨e, hsteps_mem j, rfl, rfl, hE⟩
                · exact hv q h2
            · rw [hst_mid_Rest z hzp hzq] at hz
              exact hv z hz
        have hout_mid : st (vis outP) = true → st_mid (vis outP) = true := by
          intro ho
          have hne_p : outP ≠ p := by
            intro h; have := congrArg (fun u => u.1.val) h; dsimp only [outP, p] at this
            have := step.1.isLt; omega
          by_cases hzq : outP = q
          · rw [hzq] at ho ⊢
            rw [show st_mid (vis q) = _ from hgc.2.1]
            cases E <;> simp [ho]
          · rwa [hst_mid_Rest outP hne_p hzq]
        let B' := rBase + 1 + 2 * (j.val + 1)
        have hf_mid : ∀ w : Fin W, B' ≤ w.val → st_mid w = s₀ w := by
          intro w hw
          have hw_ge : rBase + 1 + 2 * (j.val + 1) ≤ w.val := hw
          have ha_lt := (finProdFinEquiv p).isLt
          have hb_lt := (finProdFinEquiv q).isLt
          have hgc_w := hgc.2.2 w
            (fun h => by have hv' := congrArg Fin.val h; dsimp only [vis] at hv'; omega)
            (fun h => by have hv' := congrArg Fin.val h; dsimp only [vis] at hv'; omega)
            (fun h => by have hv' := congrArg Fin.val h; rw [hxw_val] at hv'; omega)
            (fun h => by have hv' := congrArg Fin.val h; rw [hnw_val] at hv'; omega)
          exact hgc_w.trans (hf w (by omega))
        have hB'_rest : ∀ j' ∈ rest, B' ≤ rBase + 1 + 2 * j'.val := by
          intro j' hj'
          have := hj_lt_rest j' hj'
          dsimp only [B']
          omega
        obtain ⟨hv_end, hpot_rest, hout_end, heq_rest⟩ :=
          ih B' st_mid hB'_rest hpw_rest hv_mid hf_mid
        dsimp only
        rw [List.flatMap_cons, evalGates_append]
        change ValidState (evalGates (rest.flatMap (edgeGates r)) st_mid) ∧ _
        refine ⟨hv_end, hstep_pot.1.trans hpot_rest, fun ho => hout_end (hout_mid ho),
          fun heq => ?_⟩
        have heq1 : lyapunovPotential vis st_mid = lyapunovPotential vis st :=
          le_antisymm (hpot_rest.trans_eq heq) hstep_pot.1
        have heq2 : lyapunovPotential vis (evalGates (rest.flatMap (edgeGates r)) st_mid) =
            lyapunovPotential vis st_mid :=
          le_antisymm (heq.le.trans hstep_pot.1) hpot_rest
        obtain ⟨hall_mid, hpush_j⟩ := hstep_pot.2 heq1
        obtain ⟨hall_end, hpush_rest⟩ := heq_rest heq2
        refine ⟨fun z => (hall_end z).trans (hall_mid z), fun j' hj' => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hmem
        · exact hpush_j
        · intro hact hst_j'
          rw [← hall_mid] at hst_j'
          rw [← hall_mid]
          exact hpush_rest j' hmem hact hst_j'
    -- Assemble round r
    set s₂ := evalGates ((List.finRange (S - 1)).map targetGate) s₁
    obtain ⟨hv₂, hpot₂, hout₂, hf₂, heq₂⟩ := htarget_loop (List.finRange (S - 1)) s₁ hval₁ hs₁_above
    have hpw_fin : (List.finRange K).Pairwise (fun a b : Fin K => a.val < b.val) :=
      List.pairwise_lt_finRange K
    obtain ⟨hv₃, hpot₃, hout₃, heq₃⟩ := hedge_loop (List.finRange K)
      (rBase + 1) s₂ (fun j _ => by omega) hpw_fin hv₂ hf₂
    have hs'_eq : evalGates (roundGates r) s =
        evalGates ((List.finRange K).flatMap (edgeGates r)) s₂ := by
      simp [roundGates, List.cons_append, evalGates, evalGates_append, s₁, s₂]
    dsimp only
    rw [hs'_eq]
    refine ⟨hv₃, hpot₁.1.trans (hpot₂.trans hpot₃),
      fun ho => hout₃ (hout₂ (hout₁ ho)), fun heq => ?_⟩
    have heq_a : lyapunovPotential vis s₁ = lyapunovPotential vis s :=
      le_antisymm ((hpot₂.trans hpot₃).trans_eq heq) hpot₁.1
    have heq_b : lyapunovPotential vis s₂ = lyapunovPotential vis s₁ :=
      le_antisymm ((hpot₃.trans_eq heq).trans hpot₁.1) hpot₂
    have heq_c : lyapunovPotential vis (evalGates ((List.finRange K).flatMap (edgeGates r)) s₂) =
        lyapunovPotential vis s₂ :=
      le_antisymm (heq.le.trans (hpot₁.1.trans hpot₂)) hpot₃
    obtain ⟨hstart_true, hall₁⟩ := hpot₁.2 heq_a
    obtain ⟨hall₂, htarg_imp⟩ := heq₂ heq_b
    obtain ⟨-, hedge_imp⟩ := heq₃ heq_c
    have hall₂' : ∀ p, s₂ (vis p) = s₁ (vis p) := hall₂
    refine ⟨hstart_true, fun t ht_true => ?_, fun t u v hadj hu_true => ?_⟩
    · have h1 := htarg_imp t (List.mem_finRange t) (by rwa [hall₁])
      rwa [hall₁] at h1
    · rcases hadj with ⟨⟨src, dst, lab⟩, hedge, rfl, rfl, hact⟩
      obtain ⟨j, hj⟩ := hmem_steps (t := t) hedge
      have h1 : s₂ (vis (⟨(steps[j]).1.val, by have := (steps[j]).1.isLt; omega⟩,
          (steps[j]).2.1)) = true := by
        rw [hall₂', hall₁]
        simpa [hj] using hu_true
      have h2 := hedge_imp j (List.mem_finRange j) (by simpa [hj] using hact) h1
      rw [hall₂', hall₁] at h2
      simpa [hj] using h2
  -- Iterate across all S ^ 3 rounds
  let stAt (k : ℕ) : Fin W → Bool :=
    evalGates (((List.finRange (S ^ 3)).take k).flatMap roundGates) s₀
  have hstAt_succ {k : ℕ} (hk : k < S ^ 3) :
      stAt (k + 1) = evalGates (roundGates ⟨k, hk⟩) (stAt k) := by
    have hk' : k < (List.finRange (S ^ 3)).length := by simp [hk]
    simp only [stAt, List.take_succ_eq_append_getElem hk', List.flatMap_append, evalGates_append,
      List.getElem_finRange, List.flatMap_singleton]
    have hfin : (Fin.cast List.length_finRange ⟨k, hk'⟩ : Fin (S ^ 3)) = ⟨k, hk⟩ := Fin.ext rfl
    rw [hfin]
  have hstAt_fresh (k : ℕ) (hk : k ≤ S ^ 3) :
      ∀ w : Fin W, S * S + k * M ≤ w.val → stAt k w = s₀ w := by
    intro w hw
    refine evalGates_unchanged_above (H := S * S + k * M) (fun g hg => ?_) s₀ hw
    simp only [List.mem_flatMap] at hg
    rcases hg with ⟨r, hr_mem, hgr⟩
    have hr_lt : r.val < k := by
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hr_mem
      rw [List.length_take] at hidx
      have hidx_lt : idx < k := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
      rw [List.getElem_take, List.getElem_finRange] at hget
      have hr_eq : r.val = idx := by rw [← hget]; rfl
      omega
    obtain ⟨hf, hs⟩ := hround_below r g hgr
    have hmul_le : S * S + (r.val + 1) * M ≤ S * S + k * M :=
      Nat.add_le_add_left (Nat.mul_le_mul_right M (Nat.succ_le_of_lt hr_lt)) _
    exact ⟨lt_of_lt_of_le hf hmul_le, lt_of_lt_of_le hs hmul_le⟩
  have hstAt_valid : ∀ k ≤ S ^ 3, ValidState (stAt k) := by
    intro k hk
    induction k with
    | zero =>
      intro p hp
      have h0 : stAt 0 = s₀ := rfl
      rw [h0, hs₀_vis p, decide_eq_true_iff] at hp
      subst hp
      exact .refl
    | succ k ih =>
      rw [hstAt_succ (by omega)]
      exact (hround_prop ⟨k, by omega⟩ (stAt k) (hstAt_fresh k (by omega)) (ih (by omega))).1
  have hstAt_mono_out : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ S ^ 3 →
      stAt k₁ (vis outP) = true → stAt k₂ (vis outP) = true := by
    intro k₁ k₂ h12 hk2 ho
    induction h12 with
    | refl => exact ho
    | @step m hm ih =>
      rw [hstAt_succ (by omega)]
      exact (hround_prop ⟨m, by omega⟩ (stAt m) (hstAt_fresh m (by omega))
        (hstAt_valid m (by omega))).2.2.1 (ih (by omega))
  have hend_eq : C.evalState x = stAt (S ^ 3) := by
    have htake : (List.finRange (S ^ 3)).take (S ^ 3) = List.finRange (S ^ 3) :=
      List.take_of_length_le (by simp)
    simp [ComparatorCircuit.evalState, C, allGates, stAt, htake, s₀]
  -- Prove C.eval x = N.evalDir x
  rw [Bool.eq_iff_iff, N.evalDir_eq_true]
  change C.evalState x (vis outP) = true ↔ _
  rw [hend_eq]
  constructor
  · intro hout
    exact hstAt_valid (S ^ 3) le_rfl outP hout
  · intro hreach
    -- Lyapunov stabilization: Ψ(stAt 0) ≥ 1, Ψ(stAt (S ^ 3)) ≤ S ^ 3, so some r < S ^ 3 stabilizes
    have hpot_init : 1 ≤ lyapunovPotential vis (stAt 0) := by
      have h0 : stAt 0 (vis startP) = true := by
        change s₀ (vis startP) = true
        simp [hs₀_vis startP]
      calc 1 = (startP.1.val + 1) * (stAt 0 (vis startP)).toNat := by simp [startP, h0]
        _ ≤ lyapunovPotential vis (stAt 0) :=
            Finset.single_le_sum
              (f := fun p : Fin S × Fin S => (p.1.val + 1) * (stAt 0 (vis p)).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ startP)
    have hpot_top : lyapunovPotential vis (stAt (S ^ 3)) ≤ S ^ 3 := by
      calc lyapunovPotential vis (stAt (S ^ 3))
          ≤ ∑ _p : Fin S × Fin S, S := by
            refine Finset.sum_le_sum fun p _ => ?_
            have hp : p.1.val + 1 ≤ S := p.1.isLt
            have hb : (stAt (S ^ 3) (vis p)).toNat ≤ 1 := by cases stAt (S ^ 3) (vis p) <;> decide
            nlinarith
        _ = S ^ 3 := by simp [Fintype.card_prod, Fintype.card_fin]; ring
    have hex_stab : ∃ k : Fin (S ^ 3),
        lyapunovPotential vis (stAt (k.val + 1)) = lyapunovPotential vis (stAt k.val) := by
      by_contra hno
      push Not at hno
      have hinc : ∀ m ≤ S ^ 3, 1 + m ≤ lyapunovPotential vis (stAt m) := by
        intro m hm
        induction m with
        | zero => simpa using hpot_init
        | succ m ih =>
          have hle : lyapunovPotential vis (stAt m) ≤ lyapunovPotential vis (stAt (m + 1)) := by
            rw [hstAt_succ (by omega)]
            exact (hround_prop ⟨m, by omega⟩ (stAt m) (hstAt_fresh m (by omega))
              (hstAt_valid m (by omega))).2.1
          have hne : lyapunovPotential vis (stAt (m + 1)) ≠ lyapunovPotential vis (stAt m) :=
            hno ⟨m, by omega⟩
          have hih := ih (by omega)
          omega
      have htop := hinc (S ^ 3) le_rfl
      omega
    obtain ⟨r, hr_stab⟩ := hex_stab
    rw [hstAt_succ r.isLt] at hr_stab
    obtain ⟨hstart_r, htarg_r, hedge_r⟩ :=
      (hround_prop r (stAt r.val) (hstAt_fresh r.val r.isLt.le)
        (hstAt_valid r.val r.isLt.le)).2.2.2 hr_stab
    obtain ⟨L, f, hfinj, hf0, hfl, hfstep, -⟩ :=
      exists_injective_reachInLocal_of_reflTransGen hreach
    have hL_lt : L < S := by
      have hc := Fintype.card_le_of_injective f hfinj
      simp only [Fintype.card_fin] at hc
      omega
    have hwalk : ∀ q (hq : q ≤ L),
        stAt r.val (vis (⟨q, by omega⟩, f ⟨q, by omega⟩)) = true := by
      intro q hq
      induction q with
      | zero =>
        have hp_eq : (⟨0, by omega⟩, f ⟨0, by omega⟩) = startP := Prod.ext (Fin.ext rfl) hf0
        rw [hp_eq]
        exact hstart_r
      | succ q ih =>
        have hstep_q : N.dirAdj x (f ⟨q, by omega⟩) (f ⟨q + 1, by omega⟩) :=
          hfstep ⟨q, by omega⟩
        exact hedge_r ⟨q, by omega⟩ hstep_q (ih (by omega))
    have hL_true : stAt r.val (vis (⟨L, hL_lt⟩, N.target)) = true := by
      have hfl' : f ⟨L, by omega⟩ = N.target := hfl
      simpa [hfl'] using hwalk L le_rfl
    have hpad : ∀ d (hd : L + d ≤ S - 1),
        stAt r.val (vis (⟨L + d, by omega⟩, N.target)) = true := by
      intro d hd
      induction d with
      | zero => simpa using hL_true
      | succ d ih =>
        have := htarg_r ⟨L + d, by omega⟩ (ih (by omega))
        simpa [Nat.add_assoc] using this
    have hout_r : stAt r.val (vis outP) = true := by
      have hsub : L + (S - 1 - L) = S - 1 := by omega
      simpa [outP, hsub] using hpad (S - 1 - L) (by omega)
    exact hstAt_mono_out r.isLt.le le_rfl hout_r

/-- Cyclic `S³`-Lyapunov `gatedCompare` compiler proving `MonotoneNL ⊆ ComparatorP` and
`dirStConnBitsLang ∈ ComparatorP`. -/
theorem exists_comparatorCircuit_of_dirSwitchingNetwork_and_MonotoneNL_subset :
    (∀ {n : ℕ} (N : Monotone.MonotoneSwitchingNetwork n), ∃ C : ComparatorCircuit n,
      C.Computes N.evalDir ∧
      C.size ≤ N.size ^ 3 * (1 + N.size + 4 * N.size ^ 3 * (n + 1)) ∧
      C.wires ≤ N.size ^ 2 + N.size ^ 3 * (1 + 2 * N.size ^ 3 * (n + 1))) ∧
    Monotone.MonotoneNL ⊆ ComparatorP ∧
    Monotone.dirStConnBitsLang ∈ ComparatorP := by
  have hcomp : ∀ {n : ℕ} (N : Monotone.MonotoneSwitchingNetwork n), ∃ C : ComparatorCircuit n,
      C.Computes N.evalDir ∧
      C.size ≤ N.size ^ 3 * (1 + N.size + 4 * N.size ^ 3 * (n + 1)) ∧
      C.wires ≤ N.size ^ 2 + N.size ^ 3 * (1 + 2 * N.size ^ 3 * (n + 1)) :=
    fun N => compileDirSwitchingNetwork_aux N
  have hsub : Monotone.MonotoneNL ⊆ ComparatorP := by
    rintro L ⟨s, hs, hN⟩
    let B : ℕ → ℕ := fun n =>
      (s n) ^ 3 * (1 + s n + 4 * (s n) ^ 3 * (n + 1)) +
        ((s n) ^ 2 + (s n) ^ 3 * (1 + 2 * (s n) ^ 3 * (n + 1)))
    have hB : PolynomiallyBounded B := by fun_prop
    refine ⟨B, hB, fun n => ?_⟩
    obtain ⟨N, hNc, hNs⟩ := hN n
    obtain ⟨C, hCc, hCsz, hCw⟩ := hcomp N
    have hsz_le : N.size ^ 3 * (1 + N.size + 4 * N.size ^ 3 * (n + 1)) ≤
        (s n) ^ 3 * (1 + s n + 4 * (s n) ^ 3 * (n + 1)) := by gcongr
    have hw_le : N.size ^ 2 + N.size ^ 3 * (1 + 2 * N.size ^ 3 * (n + 1)) ≤
        (s n) ^ 2 + (s n) ^ 3 * (1 + 2 * (s n) ^ 3 * (n + 1)) := by gcongr
    refine ⟨C, fun x => (hCc x).trans (hNc x), ?_, ?_⟩ <;> dsimp only [B] <;> omega
  exact ⟨hcomp, hsub, hsub Monotone.dirStConnBitsLang_mem_MonotoneNL⟩

end Cslib.Circuits.Comparator

end
