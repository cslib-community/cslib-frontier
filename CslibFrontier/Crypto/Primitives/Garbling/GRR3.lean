/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Basic
public import CslibFrontier.Crypto.Primitives.Garbling.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Simulator
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Reduction
public import CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Privacy
public import CslibFrontier.Crypto.Primitives.Garbling.Asymptotic
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PMFSwap

/-!
# Garbled Row Reduction (GRR3) for Boolean circuits

Naor–Pinkas–Sumner (1999) garbled row reduction (`GRR3`) over point-and-permute garbling: each
gate's all-false permuted row `00` is forced to encrypt the all-zero ciphertext by choosing the
gate output wire's `mask00.snd`-permuted key and permutation bit deterministically from the PRF mask
of row `00`. The `00` ciphertext is omitted from every gate table, cutting the garbled-table size
from `4` to `3` labels per gate (a `25%` gate-table reduction over `PointPermute`).

So that the garbling scheme also satisfies `Scheme.NonDegenerate` ([BellareHoangRogaway2012], §3.1)
for arbitrary `ValidCircuit` shapes, the `m` output-wire permutation offsets `outFlip` are carried
explicitly alongside the 3-row gate tables while `decInfo` is simply `m` fresh random coin bits.
The typed construction over `Circuit σ n m` keeps the exact 3-row table `NonZeroRow` (`3 * s`
ciphertexts for `s` binary gates), proves correctness by lifting to `Basic.lean`'s
`Garbled.run_garbleWith`, and proves a typed `n + C.size`-step PRF hybrid bound
(`advantage_realGame3_simGame3_le`), which lifts to asymptotic `PrvSimSecureUniversal`,
`PrvSimSecure`, and obliviousness simulation (`obvSimAdvantage`).

## Main definitions

* `Cslib.Crypto.Garbling.GRR3.NonZeroRow`, `Cslib.Crypto.Garbling.GRR3.Garbled3`: typed 3-row
  garbled tables and garbled circuits over `Circuit σ n m`.
* `Cslib.Crypto.Garbling.GRR3.garble3With`, `Cslib.Crypto.Garbling.GRR3.Garbled3.run`: typed
  GRR3 garbling and evaluation.
* `Cslib.Crypto.Garbling.GRR3.scheme` (in the companion Scheme submodule): word-level garbling
  scheme `Scheme ValidCircuit`.
* `Cslib.Crypto.Garbling.GRR3.simWord`, `Cslib.Crypto.Garbling.GRR3.simObvWord` (in the companion
  Simulator submodule): universal strict-PPT simulators for `prv.sim` and `obv.sim`.

## Main results

* `Cslib.Crypto.Garbling.GRR3.card_nonZeroRow`: binary circuits have exactly `3 * s` table rows.
* `Cslib.Crypto.Garbling.GRR3.garbleTable_grr3_zero`: row `00` of every gate table vanishes.
* `Cslib.Crypto.Garbling.GRR3.advantage_realGame3_simGame3_le`: typed hybrid PRF bound.
* `Cslib.Crypto.Garbling.GRR3.length_fnWord`, `Cslib.Crypto.Garbling.GRR3.length_fnWord_lt` (in
  the companion Scheme submodule): exact `3 * (k + 2)` per-gate ciphertext size and strict size
  reduction vs `PointPermute`.
* `Cslib.Crypto.Garbling.GRR3.scheme_isValid`, `Cslib.Crypto.Garbling.GRR3.scheme_wellTyped`,
  `Cslib.Crypto.Garbling.GRR3.scheme_isEfficient` (in the companion Scheme submodule): validity,
  typing, and efficiency.
* `Cslib.Crypto.PseudorandomFunction.negligible_prvSimAdvantage_grr3`,
  `Cslib.Crypto.PseudorandomFunction.prvSimSecureUniversal_grr3`,
  `Cslib.Crypto.PseudorandomFunction.prvSim_grr3`,
  `Cslib.Crypto.PseudorandomFunction.negligible_obvSimAdvantage_simObvWord` (in the companion
  Privacy submodule, via the hybrid reduction in the companion Reduction submodule): asymptotic
  `prv.sim` and `obv.sim` security from any `PseudorandomFunction`.

## Scope

This module and its companion submodules (`GRR3.Scheme`, `GRR3.Simulator`, `GRR3.Reduction`,
`GRR3.Privacy`) formalize Naor–Pinkas–Sumner (1999) 3-row garbled row reduction (`GRR3`) in the
standard model against uniform strict-PPT single-query adversaries; adaptive/multi-query security
and 2-row reductions (GRR2 / half-gates) are out of scope. Naor, Pinkas, and Sumner (1999) is cited
in plain prose because it is not yet in `references.bib`.

## References

* Naor, Pinkas, and Sumner (1999), Privacy Preserving Auctions and Mechanism Design
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling.GRR3

open Cslib.Circuits Probability
open scoped NNReal

/-! ## Typed 3-row garbled circuits -/

section Typed

variable {σ : Signature} {K T : Type} {n m s : ℕ}

/-- A garbled-table row excluding the all-false permuted row `fun _ => false`, which GRR3 omits. -/
structure NonZeroRow (τ : Circuit.Topology n m s) where
  /-- The gate index. -/
  gate : Fin s
  /-- The permuted colour vector of the gate's inputs. -/
  colours : Fin (τ.arity gate) → Bool
  /-- Proof that at least one colour is `true` (so this row is not `00`). -/
  nonZero : colours ≠ fun _ => false
  deriving DecidableEq

/-- Embed a non-zero row into `Row τ`. -/
@[expose] def NonZeroRow.toRow {τ : Circuit.Topology n m s} (r : NonZeroRow τ) : Row τ :=
  ⟨r.gate, r.colours⟩

/-- Equivalence between `NonZeroRow τ` and the subtype of non-`00` rows in `Row τ`. -/
def nonZeroRowSubtypeEquiv (τ : Circuit.Topology n m s) :
    NonZeroRow τ ≃ { r : Row τ // r.snd ≠ fun _ => false } where
  toFun r := ⟨⟨r.gate, r.colours⟩, r.nonZero⟩
  invFun r := ⟨r.val.fst, r.val.snd, r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (τ : Circuit.Topology n m s) : Fintype (NonZeroRow τ) :=
  Fintype.ofEquiv _ (nonZeroRowSubtypeEquiv τ).symm

/-- Binary gates have exactly `3` non-zero rows, so `NonZeroRow τ` has cardinality `3 * s`. -/
theorem card_nonZeroRow (τ : Circuit.Topology n m s) (hτ : ∀ g, τ.arity g = 2) :
    Fintype.card (NonZeroRow τ) = 3 * s := by
  have h1 : Fintype.card (NonZeroRow τ) =
      Fintype.card ((g : Fin s) × { c : Fin (τ.arity g) → Bool // c ≠ fun _ => false }) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun r => ⟨r.gate, ⟨r.colours, r.nonZero⟩⟩
        invFun := fun p => ⟨p.fst, p.snd.val, p.snd.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_sigma]
  have hgate : ∀ g : Fin s,
      Fintype.card { c : Fin (τ.arity g) → Bool // c ≠ fun _ => false } = 3 := by
    intro g
    have hcard : Fintype.card (Fin (τ.arity g) → Bool) = 4 := by
      simp [hτ g]
    have hcomp :=
      Fintype.card_subtype_compl (fun c : Fin (τ.arity g) → Bool => c = fun _ => false)
    have hzero : Fintype.card { c : Fin (τ.arity g) → Bool // c = fun _ => false } = 1 :=
      Fintype.card_unique
    change Fintype.card { c : Fin (τ.arity g) → Bool // ¬(c = fun _ => false) } = 3
    omega
  simp [hgate, mul_comm]

/-- A typed GRR3 garbled circuit: `3` ciphertexts per gate (`table`), `m` output-colour offsets
(`outFlip`), plus input encoding and decoding information. -/
structure Garbled3 (τ : Circuit.Topology n m s) (K : Type) where
  /-- The `3 * s` ciphertext entries indexed by non-zero rows. -/
  table : NonZeroRow τ → K × Bool
  /-- Output-colour flips masking the real output wire colours with `decoding`. -/
  outFlip : Fin m → Bool
  /-- Input encoding table (two keys and a colour bit per input wire). -/
  encoding : Fin n → Bool → K × Bool
  /-- Decoding mask on the `m` output wires. -/
  decoding : Fin m → Bool

/-- Expand a 3-row table to a full 4-row table by placing `0` at every `00` row. -/
@[expose] def expandTable [Zero K] {τ : Circuit.Topology n m s}
    (t : NonZeroRow τ → K × Bool) (r : Row τ) : K × Bool :=
  if h : r.snd = fun _ => false then 0 else t ⟨r.fst, r.snd, h⟩

/-- View a `Garbled3` as a full `Garbled` circuit (ignoring `outFlip`). -/
@[expose] def Garbled3.toGarbled [Zero K] {τ : Circuit.Topology n m s}
    (gb3 : Garbled3 τ K) : Garbled τ K where
  table := expandTable gb3.table
  encoding := gb3.encoding
  decoding := gb3.decoding

/-- Per-wire permutation bit and key pair computed during GRR3 garbling. -/
@[ext] structure WireState (K : Type*) where
  /-- Wire permutation bit. -/
  perm : Bool
  /-- Wire key for colour `false` or `true`. -/
  key : Bool → K

/-- Fuel-indexed recursion computing GRR3 wire states cleanly in topological order. -/
@[expose] def wireStateAux [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) :
    ℕ → Wire n C.size → WireState K
  | 0, .input i => ⟨permIn i, fun c => baseKey (.input i, c)⟩
  | 0, .gate _ => ⟨false, fun _ => 0⟩
  | _ + 1, .input i => ⟨permIn i, fun c => baseKey (.input i, c)⟩
  | fuel + 1, .gate g =>
    let inSt : Fin (C.topology.arity g) → WireState K :=
      fun a => wireStateAux C I F tw permIn baseKey fuel (C.topology.wires g a)
    let mask00 : K × Bool :=
      ∑ a : Fin (C.topology.arity g),
        F ((inSt a).key false) (tw ⟨⟨g, fun _ => false⟩, a⟩)
    let b00 : Bool := I (C.program.lines g).op fun a => (inSt a).perm
    ⟨mask00.snd + b00, fun c => if c = mask00.snd then -mask00.fst else baseKey (.gate g, true)⟩

/-- Topological fuel sufficient to reach wire `w`. -/
@[expose] def wireFuel {n s : ℕ} : Wire n s → ℕ
  | .input _ => 0
  | .gate g => g.val + 1

private theorem wireFuel_input_lt {σ : Signature} {n m : ℕ} (C : Circuit σ n m)
    (g : Fin C.size) (a : Fin (C.topology.arity g)) :
    wireFuel (C.topology.wires g a) ≤ g.val := by
  have hord := C.isOrdered_topology g a
  cases hw : C.topology.wires g a with
  | input i => simp [wireFuel]
  | gate g' =>
    have hlt : n + g'.val < n + g.val := by
      simpa [Wire.toNat, hw] using hord
    simp only [wireFuel]
    omega

private theorem wireStateAux_indep [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) :
    ∀ fuel w, wireFuel w ≤ fuel →
      wireStateAux C I F tw permIn baseKey fuel w =
        wireStateAux C I F tw permIn baseKey (wireFuel w) w := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro w hw
    cases w with
    | input i => cases fuel <;> rfl
    | gate g =>
      cases fuel with
      | zero => simp [wireFuel] at hw
      | succ fuel =>
        have hin : ∀ a, wireStateAux C I F tw permIn baseKey fuel (C.topology.wires g a) =
            wireStateAux C I F tw permIn baseKey g.val (C.topology.wires g a) := by
          intro a
          have hlt1 : wireFuel (C.topology.wires g a) ≤ fuel := by
            have := wireFuel_input_lt C g a
            simp only [wireFuel] at hw
            omega
          have hlt2 : wireFuel (C.topology.wires g a) ≤ g.val := wireFuel_input_lt C g a
          have hg : g.val ≤ fuel := by simp only [wireFuel] at hw; omega
          rw [ih fuel Nat.le.refl _ hlt1]
          cases hgval : g.val with
          | zero =>
            rw [← ih 0 (by omega) _ (by simpa [hgval] using hlt2)]
          | succ m =>
            rw [← ih (m + 1) (by omega) _ (by simpa [hgval] using hlt2)]
        dsimp only [wireStateAux, wireFuel]
        have hmask : (∑ a, F ((wireStateAux C I F tw permIn baseKey fuel
            (C.topology.wires g a)).key false) (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
            ∑ a, F ((wireStateAux C I F tw permIn baseKey g.val
              (C.topology.wires g a)).key false) (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
          Finset.sum_congr rfl fun a _ => by rw [hin a]
        have hb : (I (C.program.lines g).op fun a =>
            (wireStateAux C I F tw permIn baseKey fuel (C.topology.wires g a)).perm) =
            I (C.program.lines g).op fun a =>
              (wireStateAux C I F tw permIn baseKey g.val (C.topology.wires g a)).perm := by
          congr 1
          funext a
          exact congrArg WireState.perm (hin a)
        rw [hmask, hb]

/-- The GRR3 state `(perm, key)` of wire `w`. -/
@[expose] def grr3WireState [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (w : Wire n C.size) :
    WireState K :=
  wireStateAux C I F tw permIn baseKey (wireFuel w) w

@[simp] theorem grr3WireState_input [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (i : Fin n) :
    grr3WireState C I F tw permIn baseKey (.input i) =
      ⟨permIn i, fun c => baseKey (.input i, c)⟩ :=
  rfl

theorem grr3WireState_gate [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (g : Fin C.size) :
    grr3WireState C I F tw permIn baseKey (.gate g) =
      let inSt := fun a => grr3WireState C I F tw permIn baseKey (C.topology.wires g a)
      let mask00 := ∑ a, F ((inSt a).key false) (tw ⟨⟨g, fun _ => false⟩, a⟩)
      let b00 := I (C.program.lines g).op fun a => (inSt a).perm
      ⟨mask00.snd + b00,
        fun c => if c = mask00.snd then -mask00.fst else baseKey (.gate g, true)⟩ := by
  have hin : ∀ a, wireStateAux C I F tw permIn baseKey g.val (C.topology.wires g a) =
      grr3WireState C I F tw permIn baseKey (C.topology.wires g a) := fun a =>
    wireStateAux_indep C I F tw permIn baseKey g.val _ (wireFuel_input_lt C g a)
  change wireStateAux C I F tw permIn baseKey (g.val + 1) (.gate g) = _
  dsimp only [wireStateAux]
  have hmask : (∑ a, F ((wireStateAux C I F tw permIn baseKey g.val
      (C.topology.wires g a)).key false) (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
      ∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
        (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
    Finset.sum_congr rfl fun a _ => by rw [hin a]
  have hb : (I (C.program.lines g).op fun a =>
      (wireStateAux C I F tw permIn baseKey g.val (C.topology.wires g a)).perm) =
      I (C.program.lines g).op fun a =>
        (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm := by
    congr 1
    funext a
    exact congrArg WireState.perm (hin a)
  rw [hmask, hb]

/-- GRR3 wire permutation bits. -/
@[expose] def grr3Perm [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (w : Wire n C.size) : Bool :=
  (grr3WireState C I F tw permIn baseKey w).perm

/-- GRR3 wire keys. -/
@[expose] def grr3Key [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (p : Wire n C.size × Bool) : K :=
  (grr3WireState C I F tw permIn baseKey p.fst).key p.snd

private theorem bool_add_self (b : Bool) : b + b = false := by cases b <;> rfl

private theorem bool_add_false (b : Bool) : b + false = b := by cases b <;> rfl

private theorem bool_add_cancel (a b : Bool) : a + (b + a) = b := by
  cases a <;> cases b <;> rfl

private theorem bool_add_left_cancel (a b : Bool) : a + (a + b) = b := by
  cases a <;> cases b <;> rfl

/-- Key identity of GRR3: row `00` of `Basic.garbleTable` vanishes identically. -/
theorem garbleTable_grr3_zero [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (g : Fin C.size) :
    garbleTable C I F tw (grr3Key C I F tw permIn baseKey) (grr3Perm C I F tw permIn baseKey)
      ⟨g, fun _ => false⟩ = 0 := by
  simp only [garbleTable, plainRow, rowMask, grr3Key, grr3Perm, grr3WireState_gate]
  have hb : (I (C.program.lines g).op fun k =>
      false + (grr3WireState C I F tw permIn baseKey ((C.program.lines g).wires k)).perm) =
      I (C.program.lines g).op fun a =>
        (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm := by
    congr 1
    funext a
    exact zero_add _
  rw [hb]
  have hcol : (I (C.program.lines g).op fun a =>
      (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm) +
      ((∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
        (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd +
      I (C.program.lines g).op fun a =>
        (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm) =
      (∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
        (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd :=
    bool_add_cancel _ _
  ext
  · simp [hcol]
  · simp [hcol, bool_add_self, show (0 : Bool) = false from rfl]

/-- The 3-row garbled table of GRR3. -/
@[expose] def garble3Table [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (permIn : Fin n → Bool)
    (baseKey : Wire n C.size × Bool → K) (r : NonZeroRow C.topology) : K × Bool :=
  garbleTable C I F tw (grr3Key C I F tw permIn baseKey)
    (grr3Perm C I F tw permIn baseKey) r.toRow

/-- Full typed GRR3 garbling algorithm. -/
@[expose] def garble3With [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (permIn : Fin n → Bool)
    (baseKey : Wire n C.size × Bool → K) (decCoin : Fin m → Bool) :
    Garbled3 C.topology K where
  table := garble3Table C I F tw permIn baseKey
  outFlip := fun j => grr3Perm C I F tw permIn baseKey (C.outputs j) + decCoin j
  encoding := inputEncoding (grr3Key C I F tw permIn baseKey) (grr3Perm C I F tw permIn baseKey)
  decoding := decCoin

/-- Expanding `garble3Table` yields the full `Basic.garbleTable` for `(grr3Key, grr3Perm)`. -/
theorem expandTable_garble3Table [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (permIn : Fin n → Bool)
    (baseKey : Wire n C.size × Bool → K) :
    expandTable (garble3Table C I F tw permIn baseKey) =
      garbleTable C I F tw (grr3Key C I F tw permIn baseKey)
        (grr3Perm C I F tw permIn baseKey) := by
  funext ⟨g, ρ⟩
  simp only [expandTable, garble3Table, NonZeroRow.toRow]
  split_ifs with hρ
  · subst hρ
    exact (garbleTable_grr3_zero C I F tw permIn baseKey g).symm
  · rfl

/-- `toGarbled (garble3With ...)` equals `Basic.garbleWith` on `(grr3Perm, grr3Key)` up to the
random `decoding` mask. -/
theorem toGarbled_garble3With [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (decCoin : Fin m → Bool) :
    (garble3With C I F tw permIn baseKey decCoin).toGarbled =
      { garbleWith C I F tw (grr3Key C I F tw permIn baseKey)
          (grr3Perm C I F tw permIn baseKey) with
        decoding := decCoin } := by
  simp only [Garbled3.toGarbled, garble3With, garbleWith, expandTable_garble3Table]

/-- Evaluate and decode a `Garbled3` circuit on input `x`, XORing `outFlip` into the decoded
outputs. -/
@[expose] def Garbled3.run [AddCommGroup K] {τ : Circuit.Topology n m s}
    (F : K → T → K × Bool) (tw : Slot τ → T)
    (gb3 : Garbled3 τ K) (x : Fin n → Bool) (j : Fin m) : Bool :=
  gb3.toGarbled.run F tw x j + gb3.outFlip j

private theorem bool_add_mid_cancel (a b c : Bool) : a + c = a + b + (b + c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Exact correctness of typed GRR3: evaluating and decoding recovers `C.eval I x`. -/
theorem decode_Garbled3_run [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (permIn : Fin n → Bool) (baseKey : Wire n C.size × Bool → K) (decCoin : Fin m → Bool)
    (x : Fin n → Bool) :
    let gb3 := garble3With C I F tw permIn baseKey decCoin
    gb3.run F tw x = C.eval I x := by
  intro gb3
  funext j
  have hdec : gb3.toGarbled.run F tw x j =
      (garbleWith C I F tw (grr3Key C I F tw permIn baseKey)
        (grr3Perm C I F tw permIn baseKey)).run F tw x j + gb3.outFlip j := by
    rw [toGarbled_garble3With]
    simp only [Garbled.run, decode, gb3, garbleWith, garble3With, outputDecoding]
    exact bool_add_mid_cancel _ _ _
  have hbase := congrFun (Garbled.run_garbleWith C I F tw (grr3Key C I F tw permIn baseKey)
    (grr3Perm C I F tw permIn baseKey) x) j
  simp only [Garbled3.run, hdec, hbase, add_assoc, bool_add_self, bool_add_false]

/-! ### Typed privacy hybrid over `Circuit` -/

/-- A typed GRR3 adversary view `(table, outFlip, encodedInput, decoding)`. -/
@[ext] structure View3 (τ : Circuit.Topology n m s) (K : Type) where
  /-- The 3-row per gate garbled table. -/
  table : NonZeroRow τ → K × Bool
  /-- Output-colour offsets masking `decoding`. -/
  outFlip : Fin m → Bool
  /-- Active labels for the `n` input wires. -/
  input : Fin n → K × Bool
  /-- Output decoding bits. -/
  decoding : Fin m → Bool
  deriving DecidableEq

/-- The typed view obtained from `gb3` and plaintext input `x`. -/
@[expose] def Garbled3.view {τ : Circuit.Topology n m s} (gb3 : Garbled3 τ K)
    (x : Fin n → Bool) : View3 τ K where
  table := gb3.table
  outFlip := gb3.outFlip
  input := encode gb3.encoding x
  decoding := gb3.decoding

/-- The real typed GRR3 view distribution on input `x`. -/
@[expose] noncomputable def realView3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) : ProbComp (View3 C.topology K) := do
  let permIn ← ProbComp.uniform (Fin n → Bool)
  let baseKey ← ProbComp.uniform (Wire n C.size × Bool → K)
  let decCoin ← ProbComp.uniform (Fin m → Bool)
  return (garble3With C I F tw permIn baseKey decCoin).view x

/-- The real typed GRR3 distinguishing game. -/
@[expose] noncomputable def realGame3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool) :
    ProbComp Bool :=
  realView3 C I F tw x >>= D

/-- Fuel-indexed active wire labels computed by the typed GRR3 simulator. -/
@[expose] def simActiveAux [AddCommGroup K] (τ : Circuit.Topology n m s)
    (F : K → T → K × Bool) (tw : Slot τ → T) (actRand : Wire n s → K × Bool) :
    ℕ → Wire n s → K × Bool
  | 0, .input i => actRand (.input i)
  | 0, .gate _ => 0
  | _ + 1, .input i => actRand (.input i)
  | fuel + 1, .gate g =>
    let inLab := fun a => simActiveAux τ F tw actRand fuel (τ.wires g a)
    if (fun a => (inLab a).snd) = fun _ => false then
      let m := ∑ a : Fin (τ.arity g), F (inLab a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩)
      (-m.fst, m.snd)
    else actRand (.gate g)

private theorem simActiveAux_indep [AddCommGroup K] (C : Circuit σ n m)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (actRand : Wire n C.size → K × Bool) :
    ∀ fuel w, wireFuel w ≤ fuel →
      simActiveAux C.topology F tw actRand fuel w =
        simActiveAux C.topology F tw actRand (wireFuel w) w := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro w hw
    cases w with
    | input i => cases fuel <;> rfl
    | gate g =>
      cases fuel with
      | zero => simp [wireFuel] at hw
      | succ fuel =>
        have hin : ∀ a, simActiveAux C.topology F tw actRand fuel (C.topology.wires g a) =
            simActiveAux C.topology F tw actRand g.val (C.topology.wires g a) := by
          intro a
          have hlt1 : wireFuel (C.topology.wires g a) ≤ fuel := by
            have := wireFuel_input_lt C g a
            simp only [wireFuel] at hw
            omega
          have hlt2 : wireFuel (C.topology.wires g a) ≤ g.val := wireFuel_input_lt C g a
          have hg : g.val ≤ fuel := by simp only [wireFuel] at hw; omega
          rw [ih fuel Nat.le.refl _ hlt1]
          cases hgval : g.val with
          | zero => rw [← ih 0 (by omega) _ (by simpa [hgval] using hlt2)]
          | succ m => rw [← ih (m + 1) (by omega) _ (by simpa [hgval] using hlt2)]
        dsimp only [simActiveAux, wireFuel]
        simp only [hin]

/-- Active label computed by the typed GRR3 simulator for wire `w`. -/
@[expose] def simActive [AddCommGroup K] (τ : Circuit.Topology n m s)
    (F : K → T → K × Bool) (tw : Slot τ → T) (actRand : Wire n s → K × Bool)
    (w : Wire n s) : K × Bool :=
  simActiveAux τ F tw actRand (wireFuel w) w

@[simp] theorem simActive_input [AddCommGroup K] (τ : Circuit.Topology n m s)
    (F : K → T → K × Bool) (tw : Slot τ → T) (actRand : Wire n s → K × Bool) (i : Fin n) :
    simActive τ F tw actRand (.input i) = actRand (.input i) :=
  rfl

theorem simActive_gate [AddCommGroup K] (C : Circuit σ n m) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (actRand : Wire n C.size → K × Bool) (g : Fin C.size) :
    simActive C.topology F tw actRand (.gate g) =
      let inLab := fun a => simActive C.topology F tw actRand (C.topology.wires g a)
      if (fun a => (inLab a).snd) = fun _ => false then
        let m := ∑ a, F (inLab a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩)
        (-m.fst, m.snd)
      else actRand (.gate g) := by
  have hin : ∀ a, simActiveAux C.topology F tw actRand g.val (C.topology.wires g a) =
      simActive C.topology F tw actRand (C.topology.wires g a) := fun a =>
    simActiveAux_indep C F tw actRand g.val _ (wireFuel_input_lt C g a)
  change simActiveAux C.topology F tw actRand (g.val + 1) (.gate g) = _
  dsimp only [simActiveAux]
  simp only [hin]

/-- Deterministic core of the typed GRR3 simulator on output bits `y`. -/
@[expose] def simView3With [AddCommGroup K] (τ : Circuit.Topology n m s)
    (F : K → T → K × Bool) (tw : Slot τ → T) (y : Fin m → Bool)
    (actRand : Wire n s → K × Bool) (filler : NonZeroRow τ → K × Bool)
    (decCoin : Fin m → Bool) : View3 τ K :=
  let active := simActive τ F tw actRand
  { table := fun r =>
      if r.colours = fun a => (active (τ.wires r.gate a)).snd then
        active (.gate r.gate) +
          ∑ a, F (active (τ.wires r.gate a)).fst (tw ⟨r.toRow, a⟩)
      else filler r
    outFlip := fun j => y j + (active (τ.outputs j)).snd + decCoin j
    input := fun i => active (.input i)
    decoding := decCoin }

/-- The typed GRR3 simulator distribution given only `(τ, F, tw, y)`. -/
@[expose] noncomputable def simulate3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (y : Fin m → Bool) : ProbComp (View3 τ K) := do
  let actRand ← ProbComp.uniform (Wire n s → K × Bool)
  let filler ← ProbComp.uniform (NonZeroRow τ → K × Bool)
  let decCoin ← ProbComp.uniform (Fin m → Bool)
  return simView3With τ F tw y actRand filler decCoin

/-- The ideal typed GRR3 distinguishing game. -/
@[expose] noncomputable def simGame3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (y : Fin m → Bool) (D : View3 τ K → ProbComp Bool) : ProbComp Bool :=
  simulate3 τ F tw y >>= D

/-- Randomness coins of the typed GRR3 hybrid games. -/
structure HybCoins (C : Circuit σ n m) (K : Type) where
  /-- Active colours of input wires. -/
  actIn : Fin n → Bool
  /-- Active keys of input wires. -/
  actKeyIn : Fin n → K
  /-- Fresh gate key (inactive when `b00 = trace`, active when `b00 ≠ trace`). -/
  gateKey : Fin C.size → K
  /-- Inactive keys of input wires. -/
  inactKeyIn : Fin n → K
  /-- Filler ciphertexts for hidden non-zero rows. -/
  filler : NonZeroRow C.topology → K × Bool
  /-- Random PRF replacements on inactive `00`-row slots. -/
  zeroSlot : Slot C.topology → K × Bool
  /-- Output decoding coin bits. -/
  decCoin : Fin m → Bool
  deriving DecidableEq

/-- Equivalence between `HybCoins` and a nested tuple of its components. -/
def hybCoinsEquiv (C : Circuit σ n m) (K : Type) :
    HybCoins C K ≃
      (Fin n → Bool) × (Fin n → K) × (Fin C.size → K) × (Fin n → K) ×
        (NonZeroRow C.topology → K × Bool) × (Slot C.topology → K × Bool) × (Fin m → Bool) where
  toFun c := (c.actIn, c.actKeyIn, c.gateKey, c.inactKeyIn, c.filler, c.zeroSlot, c.decCoin)
  invFun := fun (actIn, actKeyIn, gateKey, inactKeyIn, filler, zeroSlot, decCoin) =>
    ⟨actIn, actKeyIn, gateKey, inactKeyIn, filler, zeroSlot, decCoin⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype K] (C : Circuit σ n m) : Fintype (HybCoins C K) :=
  Fintype.ofEquiv _ (hybCoinsEquiv C K).symm

instance [Nonempty K] (C : Circuit σ n m) : Nonempty (HybCoins C K) :=
  ⟨(hybCoinsEquiv C K).symm (Classical.arbitrary _)⟩

/-- Per-wire hybrid state storing the active colour, active key, and inactive key. -/
@[ext] structure HybWire (K : Type*) where
  /-- Active colour on the wire during evaluation of `x`. -/
  actCol : Bool
  /-- Key corresponding to `actCol`. -/
  activeKey : K
  /-- Key corresponding to `!actCol`. -/
  inactiveKey : K

/-- Fuel-indexed wire-state recursion for the hybrid and PRF reduction. -/
@[expose] def hybWireAux [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins : HybCoins C K) (slot00Over : Slot C.topology → Option (K × Bool)) :
    ℕ → Wire n C.size → HybWire K
  | 0, .input i => ⟨coins.actIn i, coins.actKeyIn i, coins.inactKeyIn i⟩
  | 0, .gate _ => ⟨false, 0, 0⟩
  | _ + 1, .input i => ⟨coins.actIn i, coins.actKeyIn i, coins.inactKeyIn i⟩
  | fuel + 1, .gate g =>
    let inSt := fun a => hybWireAux C I F tw x coins slot00Over fuel (C.topology.wires g a)
    let trace := C.program.trace I x
    let slot00 : Fin (C.topology.arity g) → K × Bool := fun a =>
      if !(inSt a).actCol then
        F (inSt a).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
      else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
        | some v => v
        | none => F (inSt a).inactiveKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
    let mask00 : K × Bool := ∑ a, slot00 a
    let b00 : Bool :=
      I (C.program.lines g).op fun a => trace (C.topology.wires g a) + (inSt a).actCol
    let permOut := mask00.snd + b00
    let actColOut := trace (.gate g) + permOut
    if b00 = trace (.gate g) then ⟨actColOut, -mask00.fst, coins.gateKey g⟩
    else ⟨actColOut, coins.gateKey g, -mask00.fst⟩

private theorem hybWireAux_indep [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins : HybCoins C K)
    (slot00Over : Slot C.topology → Option (K × Bool)) :
    ∀ fuel w, wireFuel w ≤ fuel →
      hybWireAux C I F tw x coins slot00Over fuel w =
        hybWireAux C I F tw x coins slot00Over (wireFuel w) w := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro w hw
    cases w with
    | input i => cases fuel <;> rfl
    | gate g =>
      cases fuel with
      | zero => simp [wireFuel] at hw
      | succ fuel =>
        have hin : ∀ a,
            hybWireAux C I F tw x coins slot00Over fuel (C.topology.wires g a) =
              hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a) := by
          intro a
          have hlt1 : wireFuel (C.topology.wires g a) ≤ fuel := by
            have := wireFuel_input_lt C g a
            simp only [wireFuel] at hw
            omega
          have hlt2 : wireFuel (C.topology.wires g a) ≤ g.val := wireFuel_input_lt C g a
          have hg : g.val ≤ fuel := by simp only [wireFuel] at hw; omega
          rw [ih fuel Nat.le.refl _ hlt1]
          cases hgval : g.val with
          | zero => rw [← ih 0 (by omega) _ (by simpa [hgval] using hlt2)]
          | succ m => rw [← ih (m + 1) (by omega) _ (by simpa [hgval] using hlt2)]
        dsimp only [hybWireAux, wireFuel]
        have hmask : (∑ a, if (!(hybWireAux C I F tw x coins slot00Over fuel
              (C.topology.wires g a)).actCol) = true then
              F (hybWireAux C I F tw x coins slot00Over fuel (C.topology.wires g a)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none =>
                F (hybWireAux C I F tw x coins slot00Over fuel (C.topology.wires g a)).inactiveKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
            ∑ a, if (!(hybWireAux C I F tw x coins slot00Over g.val
              (C.topology.wires g a)).actCol) = true then
              F (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none =>
                F (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).inactiveKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
          Finset.sum_congr rfl fun a _ => by rw [hin a]
        have hb : (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
              (hybWireAux C I F tw x coins slot00Over fuel (C.topology.wires g a)).actCol) =
            I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
              (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).actCol := by
          congr 1; funext a; rw [hin a]
        rw [hmask, hb]

/-- Hybrid wire state under `slot00Over`. -/
@[expose] def hybWire [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins : HybCoins C K) (slot00Over : Slot C.topology → Option (K × Bool))
    (w : Wire n C.size) : HybWire K :=
  hybWireAux C I F tw x coins slot00Over (wireFuel w) w

@[simp] theorem hybWire_input [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins : HybCoins C K) (slot00Over : Slot C.topology → Option (K × Bool)) (i : Fin n) :
    hybWire C I F tw x coins slot00Over (.input i) =
      ⟨coins.actIn i, coins.actKeyIn i, coins.inactKeyIn i⟩ :=
  rfl

theorem hybWire_gate [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins : HybCoins C K) (slot00Over : Slot C.topology → Option (K × Bool)) (g : Fin C.size) :
    hybWire C I F tw x coins slot00Over (.gate g) =
      let inSt := fun a => hybWire C I F tw x coins slot00Over (C.topology.wires g a)
      let trace := C.program.trace I x
      let slot00 : Fin (C.topology.arity g) → K × Bool := fun a =>
        if !(inSt a).actCol then
          F (inSt a).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
        else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
          | some v => v
          | none => F (inSt a).inactiveKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
      let mask00 : K × Bool := ∑ a, slot00 a
      let b00 : Bool :=
        I (C.program.lines g).op fun a => trace (C.topology.wires g a) + (inSt a).actCol
      let permOut := mask00.snd + b00
      let actColOut := trace (.gate g) + permOut
      if b00 = trace (.gate g) then ⟨actColOut, -mask00.fst, coins.gateKey g⟩
      else ⟨actColOut, coins.gateKey g, -mask00.fst⟩ := by
  have hin : ∀ a, hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a) =
      hybWire C I F tw x coins slot00Over (C.topology.wires g a) := fun a =>
    hybWireAux_indep C I F tw x coins slot00Over g.val _ (wireFuel_input_lt C g a)
  change hybWireAux C I F tw x coins slot00Over (g.val + 1) (.gate g) = _
  dsimp only [hybWireAux]
  have hmask : (∑ a, if (!(hybWireAux C I F tw x coins slot00Over g.val
        (C.topology.wires g a)).actCol) = true then
        F (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).activeKey
          (tw ⟨⟨g, fun _ => false⟩, a⟩)
      else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
        | some v => v
        | none =>
          F (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).inactiveKey
            (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
      ∑ a, if (!(hybWire C I F tw x coins slot00Over (C.topology.wires g a)).actCol) = true then
        F (hybWire C I F tw x coins slot00Over (C.topology.wires g a)).activeKey
          (tw ⟨⟨g, fun _ => false⟩, a⟩)
      else match slot00Over ⟨⟨g, fun _ => false⟩, a⟩ with
        | some v => v
        | none =>
          F (hybWire C I F tw x coins slot00Over (C.topology.wires g a)).inactiveKey
            (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
    Finset.sum_congr rfl fun a _ => by rw [hin a]
  have hb : (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
        (hybWireAux C I F tw x coins slot00Over g.val (C.topology.wires g a)).actCol) =
      I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
        (hybWire C I F tw x coins slot00Over (C.topology.wires g a)).actCol := by
    congr 1; funext a; rw [hin a]
  rw [hmask, hb]

/-- The `00`-slot override table at hybrid stage `j`. -/
@[expose] def hybSlot00Over (C : Circuit σ n m) (coins : HybCoins C K) (j : ℕ)
    (s : Slot C.topology) : Option (K × Bool) :=
  let ⟨⟨g, _⟩, a⟩ := s
  if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s) else none

/-- Hybrid `View3` built from wire states `hw`, non-zero slot overrides `slotOver`, and `hidden`. -/
@[expose] def hybView3Of [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins : HybCoins C K) (hw : Wire n C.size → HybWire K)
    (slotOver : Slot C.topology → Option (K × Bool)) (hidden : NonZeroRow C.topology → Bool) :
    View3 C.topology K where
  table r :=
    if hidden r then coins.filler r
    else
      let trace := C.program.trace I x
      let inPerm a := trace (C.topology.wires r.gate a) + (hw (C.topology.wires r.gate a)).actCol
      let outVal := I (C.program.lines r.gate).op fun a => r.colours a + inPerm a
      let outCol := outVal + (trace (.gate r.gate) + (hw (.gate r.gate)).actCol)
      let outKey :=
        if outCol = (hw (.gate r.gate)).actCol then (hw (.gate r.gate)).activeKey
        else (hw (.gate r.gate)).inactiveKey
      let mask := ∑ a,
        match slotOver ⟨r.toRow, a⟩ with
        | some v => v
        | none =>
          let key :=
            if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
              (hw (C.topology.wires r.gate a)).activeKey
            else (hw (C.topology.wires r.gate a)).inactiveKey
          F key (tw ⟨r.toRow, a⟩)
      (outKey, outCol) + mask
  outFlip j := C.program.trace I x (C.outputs j) + (hw (C.outputs j)).actCol + coins.decCoin j
  input i := (coins.actKeyIn i, coins.actIn i)
  decoding := coins.decCoin

/-- Predicate marking non-zero rows already hidden before wire index `j`. -/
@[expose] def isHiddenAt (C : Circuit σ n m) (hw : Wire n C.size → HybWire K) (j : ℕ)
    (r : NonZeroRow C.topology) : Bool :=
  decide (∃ a, r.colours a ≠ (hw (C.topology.wires r.gate a)).actCol ∧
    (C.topology.wires r.gate a).toNat < j)

/-- The `j`-th hybrid view for `0 ≤ j ≤ n + C.size`. -/
@[expose] def hybView3 [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool) (j : ℕ)
    (coins : HybCoins C K) : View3 C.topology K :=
  let hw := hybWire C I F tw x coins (hybSlot00Over C coins j)
  hybView3Of C I F tw x coins hw (fun _ => none) (isHiddenAt C hw j)

/-- The `j`-th typed hybrid distinguishing game. -/
@[expose] noncomputable def hybridGame3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool)
    (j : ℕ) : ProbComp Bool := do
  let coins ← ProbComp.uniform (HybCoins C K)
  D (hybView3 C I F tw x j coins)

/-! ### Stage `0` equals `realGame3` -/

private theorem hybWire_zero_eq_grr3 [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins : HybCoins C K) (unusedGate : Fin C.size → K) :
    let permIn : Fin n → Bool := fun i => x i + coins.actIn i
    let baseKey : Wire n C.size × Bool → K
      | (.input i, b) => if b = coins.actIn i then coins.actKeyIn i else coins.inactKeyIn i
      | (.gate g, true) => coins.gateKey g
      | (.gate g, false) => unusedGate g
    ∀ w,
      (C.program.trace I x w +
        (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).actCol =
          grr3Perm C I F tw permIn baseKey w) ∧
      (∀ c, (if c = (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).actCol then
          (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).activeKey
        else (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).inactiveKey) =
          grr3Key C I F tw permIn baseKey (w, c)) := by
  intro permIn baseKey w
  suffices h : ∀ fuel w, wireFuel w ≤ fuel →
      (C.program.trace I x w +
        (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).actCol =
          grr3Perm C I F tw permIn baseKey w) ∧
      (∀ c, (if c = (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).actCol then
          (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).activeKey
        else (hybWire C I F tw x coins (hybSlot00Over C coins 0) w).inactiveKey) =
          grr3Key C I F tw permIn baseKey (w, c)) from h (wireFuel w) w le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro w hw
    cases w with
    | input i => exact ⟨rfl, fun _ => rfl⟩
    | gate g => simp [wireFuel] at hw
  | succ fuel ih =>
    intro w hw
    cases w with
    | input i => exact ⟨rfl, fun _ => rfl⟩
    | gate g =>
      have hin : ∀ a, (C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins (hybSlot00Over C coins 0)
              (C.topology.wires g a)).actCol =
              grr3Perm C I F tw permIn baseKey (C.topology.wires g a)) ∧
          (∀ c, (if c = (hybWire C I F tw x coins (hybSlot00Over C coins 0)
              (C.topology.wires g a)).actCol then
              (hybWire C I F tw x coins (hybSlot00Over C coins 0)
                (C.topology.wires g a)).activeKey
            else (hybWire C I F tw x coins (hybSlot00Over C coins 0)
              (C.topology.wires g a)).inactiveKey) =
              grr3Key C I F tw permIn baseKey (C.topology.wires g a, c)) := by
        intro a
        have hlt : wireFuel (C.topology.wires g a) ≤ fuel := by
          have := wireFuel_input_lt C g a
          simp only [wireFuel] at hw
          omega
        exact ih _ hlt
      have hmask : (∑ a, if (!(hybWire C I F tw x coins (hybSlot00Over C coins 0)
            (C.topology.wires g a)).actCol) = true then
            F (hybWire C I F tw x coins (hybSlot00Over C coins 0) (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match hybSlot00Over C coins 0 ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hybWire C I F tw x coins (hybSlot00Over C coins 0)
                (C.topology.wires g a)).inactiveKey (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
          ∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
            (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hk := (hin a).right false
        simp only [hybSlot00Over, Nat.not_lt_zero, ↓reduceIte, grr3Key] at hk ⊢
        cases hcol : (hybWire C I F tw x coins (hybSlot00Over C coins 0)
            (C.topology.wires g a)).actCol <;> simp_all
      have hb : (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins (hybSlot00Over C coins 0)
              (C.topology.wires g a)).actCol) =
          I (C.program.lines g).op fun a =>
            (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm := by
        congr 1
        funext a
        exact (hin a).left
      dsimp only [grr3Perm, grr3Key]
      rw [hybWire_gate, grr3WireState_gate]
      dsimp only
      simp only [hmask, hb]
      split_ifs with heq
      · refine ⟨by dsimp only; exact bool_add_left_cancel _ _, fun c => ?_⟩
        dsimp only
        have hcol : C.program.trace I x (.gate g) +
            ((∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
              (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd +
              I (C.program.lines g).op fun a =>
                (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm) =
            (∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
              (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd := by
          rw [heq]
          exact bool_add_cancel _ _
        simp only [hcol, baseKey]
      · refine ⟨by dsimp only; exact bool_add_left_cancel _ _, fun c => ?_⟩
        dsimp only
        have hdiff : C.program.trace I x (.gate g) +
            ((∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
              (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd +
              I (C.program.lines g).op fun a =>
                (grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).perm) =
            !(∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
              (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd := by
          have hbool : ∀ a b c : Bool, b ≠ a → a + (c + b) = !c := by decide
          exact hbool _ _ _ heq
        simp only [hdiff]
        cases c <;>
          cases (∑ a, F ((grr3WireState C I F tw permIn baseKey (C.topology.wires g a)).key false)
            (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd <;> simp [baseKey]

/-- **Stage `0` of the typed hybrid equals `realGame3`.** -/
theorem hybridGame3_zero [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool) :
    ProbComp.eval (hybridGame3 C I F tw x D 0) = ProbComp.eval (realGame3 C I F tw x D) := by
  have hr : ProbComp.eval (realGame3 C I F tw x D) =
      (PMF.uniformOfFintype ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool))).bind
        fun p => ProbComp.eval (D ((garble3With C I F tw p.fst p.snd.fst p.snd.snd).view x)) := by
    simp only [realGame3, realView3, ProbComp.eval_bind, ProbComp.eval_uniform,
      bind_assoc, pure_bind]
    have hinner : ∀ a : Fin n → Bool,
        ((PMF.uniformOfFintype (Wire n C.size × Bool → K)).bind fun b =>
          (PMF.uniformOfFintype (Fin m → Bool)).bind fun c =>
            ProbComp.eval (D ((garble3With C I F tw a b c).view x))) =
        (PMF.uniformOfFintype ((Wire n C.size × Bool → K) × (Fin m → Bool))).bind fun bc =>
          ProbComp.eval (D ((garble3With C I F tw a bc.fst bc.snd).view x)) := fun a =>
      by simpa only [Equiv.refl_apply] using
        PMF.uniformOfFintype_bind_bind_equiv
          (Equiv.refl ((Wire n C.size × Bool → K) × (Fin m → Bool)))
          fun bc => ProbComp.eval (D ((garble3With C I F tw a bc.fst bc.snd).view x))
    simp_rw [hinner]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool)))
        fun p => ProbComp.eval (D ((garble3With C I F tw p.fst p.snd.fst p.snd.snd).view x))
  let split : ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool)) ×
      (NonZeroRow C.topology → K × Bool) × (Slot C.topology → K × Bool) ≃
      HybCoins C K × (Fin C.size → K) :=
    { toFun := fun ⟨⟨permIn, baseKey, decCoin⟩, filler, zeroSlot⟩ =>
        (⟨fun i => x i + permIn i,
          fun i => baseKey (.input i, x i + permIn i),
          fun g => baseKey (.gate g, true),
          fun i => baseKey (.input i, !(x i + permIn i)),
          filler, zeroSlot, decCoin⟩,
         fun g => baseKey (.gate g, false))
      invFun := fun ⟨coins, unused⟩ =>
        (⟨fun i => x i + coins.actIn i,
          fun p => match p with
            | (.input i, b) => if b = coins.actIn i then coins.actKeyIn i else coins.inactKeyIn i
            | (.gate g, true) => coins.gateKey g
            | (.gate g, false) => unused g,
          coins.decCoin⟩,
         coins.filler, coins.zeroSlot)
      left_inv := fun ⟨⟨permIn, baseKey, decCoin⟩, filler, zeroSlot⟩ => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
        · funext i; exact bool_add_left_cancel _ _
        · funext ⟨w, b⟩
          cases w with
          | input i =>
            dsimp only
            by_cases hxp : x i + permIn i <;> cases b <;> simp [hxp]
          | gate g => cases b <;> rfl
      right_inv := fun ⟨coins, unused⟩ => by
        obtain ⟨actIn, actKeyIn, gateKey, inactKeyIn, filler, zeroSlot, decCoin⟩ := coins
        refine Prod.ext ?_ rfl
        dsimp only
        congr 1
        · funext i; exact bool_add_left_cancel _ _
        · funext i; simp only [bool_add_left_cancel, ↓reduceIte]
        · funext i
          have hne : ∀ a b : Bool, (!a + (a + b)) ≠ b := by decide
          exact ite_eq_right_iff.mpr fun h => absurd h (hne _ _) }
  have hhyb : ProbComp.eval (hybridGame3 C I F tw x D 0) =
      (PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
        ProbComp.eval (D (hybView3 C I F tw x 0 coins)) := by
    simp only [hybridGame3, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [hhyb, hr]
  have h1 :
      ((PMF.uniformOfFintype ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool))).bind
        fun p => ProbComp.eval (D ((garble3With C I F tw p.fst p.snd.fst p.snd.snd).view x))) =
      (PMF.uniformOfFintype (HybCoins C K × (Fin C.size → K))).bind fun p =>
        ProbComp.eval (D ((garble3With C I F tw (split.symm p).fst.fst (split.symm p).fst.snd.fst
          (split.symm p).fst.snd.snd).view x)) := by
    have hconst :
        ((PMF.uniformOfFintype
            ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool))).bind fun p =>
          ProbComp.eval (D ((garble3With C I F tw p.fst p.snd.fst p.snd.snd).view x))) =
        (PMF.uniformOfFintype
            ((Fin n → Bool) × (Wire n C.size × Bool → K) × (Fin m → Bool))).bind fun p =>
          (PMF.uniformOfFintype
            ((NonZeroRow C.topology → K × Bool) × (Slot C.topology → K × Bool))).bind fun _ =>
              ProbComp.eval (D ((garble3With C I F tw p.fst p.snd.fst p.snd.snd).view x)) := by
      congr 1; funext p; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.symm_apply_apply] using PMF.uniformOfFintype_bind_bind_equiv split fun p =>
      ProbComp.eval (D ((garble3With C I F tw (split.symm p).fst.fst (split.symm p).fst.snd.fst
        (split.symm p).fst.snd.snd).view x))
  have h2 :
      ((PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
        ProbComp.eval (D (hybView3 C I F tw x 0 coins))) =
      (PMF.uniformOfFintype (HybCoins C K × (Fin C.size → K))).bind fun p =>
        ProbComp.eval (D (hybView3 C I F tw x 0 p.fst)) := by
    have hconst :
        ((PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          ProbComp.eval (D (hybView3 C I F tw x 0 coins))) =
        (PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          (PMF.uniformOfFintype (Fin C.size → K)).bind fun _ =>
            ProbComp.eval (D (hybView3 C I F tw x 0 coins)) := by
      congr 1; funext coins; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (HybCoins C K × (Fin C.size → K)))
        fun p => ProbComp.eval (D (hybView3 C I F tw x 0 p.fst))
  rw [h1, h2]
  congr 1
  funext ⟨coins, unused⟩
  dsimp only [split, Equiv.symm_symm, Equiv.coe_fn_symm_mk]
  refine congrArg (fun v => ProbComp.eval (D v)) ?_
  have hwire := hybWire_zero_eq_grr3 C I F tw x coins unused
  simp only [hybView3, hybView3Of, Garbled3.view, garble3With]
  apply View3.ext
  · funext r
    simp only [isHiddenAt, Nat.not_lt_zero, and_false, exists_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, garble3Table, garbleTable, plainRow, rowMask,
      NonZeroRow.toRow]
    have hact := (hwire (.gate r.gate)).right
    have hperm := (hwire (.gate r.gate)).left
    have hbin : (I (C.program.lines r.gate).op fun a => r.colours a +
        (C.program.trace I x (C.topology.wires r.gate a) +
          (hybWire C I F tw x coins (hybSlot00Over C coins 0)
            (C.topology.wires r.gate a)).actCol)) =
        I (C.program.lines r.gate).op fun a =>
          r.colours a + grr3Perm C I F tw (fun i => x i + coins.actIn i)
            (fun p => match p with
              | (.input i, b) => if b = coins.actIn i then coins.actKeyIn i else coins.inactKeyIn i
              | (.gate g, true) => coins.gateKey g
              | (.gate g, false) => unused g)
            ((C.program.lines r.gate).wires a) := by
      congr 1; funext a; exact congrArg (r.colours a + ·) (hwire (C.topology.wires r.gate a)).left
    congr 1
    · congr 1
      · rw [hbin, hperm, hact]
      · rw [hbin, hperm]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hwire (C.topology.wires r.gate a)).right]
  · funext j
    simp only [(hwire (C.outputs j)).left]
  · funext i
    simp only [encode, inputEncoding, grr3Key, grr3Perm, grr3WireState_input,
      bool_add_left_cancel, ↓reduceIte]
  · rfl

/-! ### PRF reduction for step `j → j + 1` -/

/-- Sequentially query `O` at `tw s` for every slot `s` satisfying `p s`. -/
@[expose] noncomputable def querySlots [Zero K] {τ : Circuit.Topology n m s} (tw : Slot τ → T)
    (p : Slot τ → Bool) : ProbOracleComp (fun _ : T => K × Bool) (Slot τ → K × Bool) :=
  (List.finRange (Fintype.card (Slot τ))).foldlM
    (fun acc idx =>
      if p ((Fintype.equivFin (Slot τ)).symm idx) then do
        let v ← ProbOracleComp.query (tw ((Fintype.equivFin (Slot τ)).symm idx))
        pure (fun s' => if s' = (Fintype.equivFin (Slot τ)).symm idx then v else acc s')
      else pure acc)
    (fun _ => 0)

private theorem run_querySlots_fold {τ : Circuit.Topology n m s} (tw : Slot τ → T)
    (p : Slot τ → Bool) (f : T → K × Bool) (l : List (Fin (Fintype.card (Slot τ))))
    (hl : l.Nodup) (acc : Slot τ → K × Bool) :
    ((l.foldlM
      (fun (acc : Slot τ → K × Bool) idx =>
        if p ((Fintype.equivFin (Slot τ)).symm idx) then do
          let v ← ProbOracleComp.query (tw ((Fintype.equivFin (Slot τ)).symm idx))
          pure (fun s' => if s' = (Fintype.equivFin (Slot τ)).symm idx then v else acc s')
        else pure acc)
      acc).run fun t => pure (f t)) =
      pure (fun s' =>
        if (Fintype.equivFin (Slot τ)) s' ∈ l ∧ p s' then f (tw s') else acc s') := by
  induction l generalizing acc with
  | nil => simp
  | cons idx tl ih =>
    simp only [List.nodup_cons] at hl
    simp only [List.foldlM_cons, ProbOracleComp.run_bind]
    set s := (Fintype.equivFin (Slot τ)).symm idx
    rcases Bool.dichotomy (p s) with hp | hp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, pure_bind]
      rw [ih hl.right]
      congr 1
      funext s'
      by_cases hs : s' = s
      · subst hs
        simp [s, hp]
      · have hne : Fintype.equivFin (Slot τ) s' ≠ idx := by
          intro h
          exact hs ((Fintype.equivFin (Slot τ)).injective
            (h.trans ((Fintype.equivFin (Slot τ)).apply_symm_apply idx).symm))
        simp [hne, List.mem_cons]
    · simp only [hp, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind,
        ProbOracleComp.run_pure]
      rw [ih hl.right]
      congr 1
      funext s'
      by_cases hs : s' = s
      · subst hs
        simp [s, hp, hl.left]
      · have hne : Fintype.equivFin (Slot τ) s' ≠ idx := by
          intro h
          exact hs ((Fintype.equivFin (Slot τ)).injective
            (h.trans ((Fintype.equivFin (Slot τ)).apply_symm_apply idx).symm))
        simp [hne, hs, List.mem_cons]

theorem run_querySlots [Zero K] {τ : Circuit.Topology n m s} (tw : Slot τ → T)
    (p : Slot τ → Bool) (f : T → K × Bool) :
    ((querySlots tw p).run fun t => pure (f t)) =
      pure (fun s => if p s then f (tw s) else 0) := by
  unfold querySlots
  have hfold := run_querySlots_fold tw p f (List.finRange _) (List.nodup_finRange _) (fun _ => 0)
  simpa only [List.mem_finRange, true_and] using hfold

/-- Single-step typed PRF adversary for hop `j → j + 1`. -/
@[expose] noncomputable def reduction3Step [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool)
    (j : ℕ) : ProbOracleComp (fun _ : T => K × Bool) Bool := do
  let coins ← ProbOracleComp.sample (ProbComp.uniform (HybCoins C K))
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
    decide ((C.topology.wires g a).toNat = j ∧
      ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
  let ans ← querySlots tw target
  let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
    let ⟨⟨g, _⟩, a⟩ := s
    if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
    else if target s then some (ans s)
    else none
  let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
    if target s then some (ans s) else none
  let hw := hybWire C I F tw x coins slot00
  ProbOracleComp.sample (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j)))

private theorem hybWire_congr_lt [AddCommGroup K] (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (x : Fin n → Bool)
    (coins₁ coins₂ : HybCoins C K) (s₁ s₂ : Slot C.topology → Option (K × Bool)) (bound : ℕ)
    (hIn : ∀ i : Fin n, i.val < bound →
      coins₁.actIn i = coins₂.actIn i ∧ coins₁.actKeyIn i = coins₂.actKeyIn i ∧
        coins₁.inactKeyIn i = coins₂.inactKeyIn i)
    (hGate : ∀ g : Fin C.size, n + g.val < bound → coins₁.gateKey g = coins₂.gateKey g)
    (hSlot : ∀ s : Slot C.topology,
      let ⟨⟨g, _⟩, _⟩ := s
      n + g.val < bound → s₁ s = s₂ s) :
    ∀ w : Wire n C.size, w.toNat < bound →
      hybWire C I F tw x coins₁ s₁ w = hybWire C I F tw x coins₂ s₂ w := by
  intro w hw
  suffices h : ∀ fuel w, wireFuel w ≤ fuel → w.toNat < bound →
      hybWire C I F tw x coins₁ s₁ w = hybWire C I F tw x coins₂ s₂ w from
    h (wireFuel w) w le_rfl hw
  intro fuel
  induction fuel with
  | zero =>
    intro w hwf hwlt
    cases w with
    | input i =>
      obtain ⟨h1, h2, h3⟩ := hIn i hwlt
      simp only [hybWire_input, h1, h2, h3]
    | gate g =>
      simp [wireFuel] at hwf
  | succ fuel ih =>
    intro w hwf hwlt
    cases w with
    | input i =>
      obtain ⟨h1, h2, h3⟩ := hIn i hwlt
      simp only [hybWire_input, h1, h2, h3]
    | gate g =>
      have hin : ∀ a, hybWire C I F tw x coins₁ s₁ (C.topology.wires g a) =
          hybWire C I F tw x coins₂ s₂ (C.topology.wires g a) := by
        intro a
        have hltf : wireFuel (C.topology.wires g a) ≤ fuel := by
          have := wireFuel_input_lt C g a
          simp only [wireFuel] at hwf
          omega
        have hltn : (C.topology.wires g a).toNat < bound :=
          lt_trans (C.isOrdered_topology g a) hwlt
        exact ih _ hltf hltn
      rw [hybWire_gate, hybWire_gate]
      dsimp only
      have hmask : (∑ a, if (!(hybWire C I F tw x coins₁ s₁
            (C.topology.wires g a)).actCol) = true then
            F (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match s₁ ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).inactiveKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
          ∑ a, if (!(hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).actCol) = true then
            F (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match s₂ ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).inactiveKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
        Finset.sum_congr rfl fun a _ => by
          rw [hin a, hSlot ⟨⟨g, fun _ => false⟩, a⟩ hwlt]
      have hb : (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).actCol) =
          I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).actCol := by
        congr 1; funext a; rw [hin a]
      have hgk : coins₁.gateKey g = coins₂.gateKey g := hGate g hwlt
      rw [hmask, hb, hgk]

private theorem exists_actCol_true_of_b00_ne (C : Circuit σ n m)
    (I : Interpretation σ Bool) (x : Fin n → Bool) (g : Fin C.size)
    (actCol : Wire n C.size → Bool)
    (hb : (I (C.program.lines g).op fun a =>
        C.program.trace I x (C.topology.wires g a) + actCol (C.topology.wires g a)) ≠
        C.program.trace I x (.gate g)) :
    ∃ a : Fin (C.topology.arity g), actCol (C.topology.wires g a) = true := by
  by_contra hnone
  push Not at hnone
  apply hb
  have hfalse : ∀ a, actCol (C.topology.wires g a) = false := by
    intro a
    cases h : actCol (C.topology.wires g a)
    · rfl
    · exact absurd h (hnone a)
  have harg : (I (C.program.lines g).op fun a =>
      C.program.trace I x (C.topology.wires g a) + actCol (C.topology.wires g a)) =
      I (C.program.lines g).op fun a => C.program.trace I x ((C.program.lines g).wires a) := by
    congr 1; funext a
    exact (congrArg (C.program.trace I x ((C.program.lines g).wires a) + ·)
      (hfalse a)).trans (bool_add_false _)
  exact harg.trans (Program.lines_eval C.program I x g)

/-- Averaged typed reduction running `reduction3Step` at a uniformly chosen wire index `j`. -/
@[expose] noncomputable def reduction3 [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool)
    [NeZero (n + C.size)] : ProbOracleComp (fun _ : T => K × Bool) Bool :=
  letI : Nonempty (Fin (n + C.size)) := Fin.pos_iff_nonempty.mp (NeZero.pos _)
  do
    let j ← ProbOracleComp.sample (ProbComp.uniform (Fin (n + C.size)))
    reduction3Step C I F tw x D j.val

/-! ### Step `j → j + 1` real and ideal experiment bridges -/

private theorem wire_toNat_injective {n s : ℕ} :
    Function.Injective (Wire.toNat : Wire n s → ℕ) :=
  fun _ _ h => (Wire.equivFin n s).injective (Fin.ext h)

private noncomputable def keyFlipGateFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (g₀ : Fin C.size) (p : HybCoins C K × K) :
    HybCoins C K × K :=
  let coins := p.fst
  let kStar := p.snd
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let inSt := fun a => hwPre (C.topology.wires g₀ a)
  let b00 := I (C.program.lines g₀).op fun a =>
    C.program.trace I x (C.topology.wires g₀ a) + (inSt a).actCol
  if hb : b00 = C.program.trace I x (.gate g₀) then
    ({ coins with gateKey := Function.update coins.gateKey g₀ kStar }, coins.gateKey g₀)
  else
    let hEx := exists_actCol_true_of_b00_ne C I x g₀ (fun w => (hwPre w).actCol) hb
    let a₀ := Classical.choose hEx
    let s₀ : Slot C.topology := ⟨⟨g₀, fun _ => false⟩, a₀⟩
    let rest1 : K := (∑ a ∈ Finset.univ.erase a₀,
      if !(inSt a).actCol then F (inSt a).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
      else coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst
    let z₀ := coins.zeroSlot s₀
    ({ coins with zeroSlot := Function.update coins.zeroSlot s₀ (-kStar - rest1, z₀.snd) },
      -(z₀.fst + rest1))

private theorem keyFlipGateFn_inv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (g₀ : Fin C.size) (hj : j < n + C.size)
    (hjn : ¬ j < n) (hg_eq : g₀ = ⟨j - n, by omega⟩) :
    ∀ p : HybCoins C K × K,
      keyFlipGateFn C I F tw x j g₀ (keyFlipGateFn C I F tw x j g₀ p) = p := by
  intro ⟨coins, kStar⟩
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let inSt := fun a => hwPre (C.topology.wires g₀ a)
  let b00 := I (C.program.lines g₀).op fun a =>
    C.program.trace I x (C.topology.wires g₀ a) + (inSt a).actCol
  by_cases hb : b00 = C.program.trace I x (.gate g₀)
  · have h1 : keyFlipGateFn C I F tw x j g₀ (coins, kStar) =
        ({ coins with gateKey := Function.update coins.gateKey g₀ kStar }, coins.gateKey g₀) := by
      dsimp only [keyFlipGateFn]
      exact dite_eq_left hb
    rw [h1]
    dsimp only [keyFlipGateFn]
    have hcongr : ∀ w, w.toNat < j →
        hybWire C I F tw x
          { coins with gateKey := Function.update coins.gateKey g₀ kStar }
          (hybSlot00Over C
            { coins with gateKey := Function.update coins.gateKey g₀ kStar } j) w =
          hwPre w := by
      intro w hw
      refine hybWire_congr_lt C I F tw x _ _ _ _ j ?_ ?_ ?_ w hw
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro g hg
        have hne : g ≠ g₀ := by
          intro heq; subst heq; subst hg_eq; simp only at hg; omega
        exact Function.update_of_ne hne _ _
      · intro s _; rfl
    have hbeq : (I (C.program.lines g₀).op fun a => C.program.trace I x (C.topology.wires g₀ a) +
          (hybWire C I F tw x
            { coins with gateKey := Function.update coins.gateKey g₀ kStar }
            (hybSlot00Over C
              { coins with gateKey := Function.update coins.gateKey g₀ kStar } j)
            (C.topology.wires g₀ a)).actCol) = b00 := by
      refine congrArg (I (C.program.lines g₀).op)
        (funext fun a : Fin (C.topology.arity g₀) => ?_)
      have hlt : (C.topology.wires g₀ a).toNat < j :=
        lt_of_lt_of_eq (C.isOrdered_topology g₀ a) (by simp [hg_eq]; omega)
      rw [hcongr _ hlt]
    rw [dite_eq_left (hbeq.trans hb)]
    refine Prod.ext ?_ (Function.update_self _ _ _)
    cases coins
    simp only [HybCoins.mk.injEq, and_true, true_and]
    exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)
  · have hEx := exists_actCol_true_of_b00_ne C I x g₀ (fun w => (hwPre w).actCol) hb
    let a₀ := Classical.choose hEx
    let s₀ : Slot C.topology := ⟨⟨g₀, fun _ => false⟩, a₀⟩
    let rest1 : K := (∑ a ∈ Finset.univ.erase a₀,
      if !(inSt a).actCol then F (inSt a).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
      else coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst
    let z₀ := coins.zeroSlot s₀
    let coins' : HybCoins C K :=
      { coins with zeroSlot := Function.update coins.zeroSlot s₀ (-kStar - rest1, z₀.snd) }
    have h1 : keyFlipGateFn C I F tw x j g₀ (coins, kStar) = (coins', -(z₀.fst + rest1)) := by
      dsimp only [keyFlipGateFn]
      exact dite_eq_right hb
    rw [h1]
    dsimp only [keyFlipGateFn]
    have hcongr : ∀ w, w.toNat < j →
        hybWire C I F tw x coins' (hybSlot00Over C coins' j) w = hwPre w := by
      intro w hw
      refine hybWire_congr_lt C I F tw x _ _ _ _ j ?_ ?_ ?_ w hw
      · intro _ _; exact ⟨rfl, rfl, rfl⟩
      · intro _ _; rfl
      · intro s hs
        have hne : s ≠ s₀ := by
          intro heq
          subst heq
          subst hg_eq
          simp only [s₀] at hs
          omega
        simp only [hybSlot00Over, coins']
        split_ifs
        · exact congrArg some (Function.update_of_ne hne _ _)
        · rfl
    have hbeq : (I (C.program.lines g₀).op fun a => C.program.trace I x (C.topology.wires g₀ a) +
          (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
            (C.topology.wires g₀ a)).actCol) = b00 := by
      refine congrArg (I (C.program.lines g₀).op)
        (funext fun a : Fin (C.topology.arity g₀) => ?_)
      have hlt : (C.topology.wires g₀ a).toNat < j :=
        lt_of_lt_of_eq (C.isOrdered_topology g₀ a) (by simp [hg_eq]; omega)
      rw [hcongr _ hlt]
    rw [dite_eq_right (fun h => hb (hbeq.symm.trans h))]
    have hinSt_a : ∀ a, hybWire C I F tw x coins' (hybSlot00Over C coins' j)
        (C.topology.wires g₀ a) = inSt a := fun a => by
      have hlt : (C.topology.wires g₀ a).toNat < j :=
        lt_of_lt_of_eq (C.isOrdered_topology g₀ a) (by simp [hg_eq]; omega)
      exact hcongr _ hlt
    have hp_eq : (fun a => (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
          (C.topology.wires g₀ a)).actCol = true) =
        (fun a => (inSt a).actCol = true) :=
      funext fun a => congrArg (· = true) (congrArg HybWire.actCol (hinSt_a a))
    have hchoose_congr : ∀ {p q : Fin (C.topology.arity g₀) → Prop}
        (hp : ∃ a, p a) (hq : ∃ a, q a), p = q →
        Classical.choose hp = Classical.choose hq := by
      intro p q hp hq heq; subst heq; rfl
    have ha₀_eq : Classical.choose (exists_actCol_true_of_b00_ne C I x g₀
        (fun w => (hybWire C I F tw x coins' (hybSlot00Over C coins' j) w).actCol)
        (fun h => hb (hbeq.symm.trans h))) = a₀ :=
      hchoose_congr _ hEx hp_eq
    have hrest : (∑ a ∈ Finset.univ.erase a₀,
        if !(hybWire C I F tw x coins' (hybSlot00Over C coins' j)
          (C.topology.wires g₀ a)).actCol then
          F (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
            (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
        else coins'.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst = rest1 := by
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hinSt_a a]
      have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).left
      have hsne : (⟨⟨g₀, fun _ => false⟩, a⟩ : Slot C.topology) ≠ s₀ := by
        intro heq
        exact hane (eq_of_heq (Sigma.ext_iff.mp heq).right)
      simp only [coins', Function.update_of_ne hsne]
    rw [ha₀_eq, hrest]
    have hk : -((-kStar - rest1) + rest1) = kStar := by abel
    have hz1 : -(-(z₀.fst + rest1)) - rest1 = z₀.fst := by abel
    have hk_eq : -((coins'.zeroSlot s₀).fst + rest1) = kStar := by
      simp only [coins', s₀, Function.update_self]; exact hk
    refine Prod.ext ?_ hk_eq
    have hzpair : (-(-(z₀.fst + rest1)) - rest1, z₀.snd) = z₀ := Prod.ext hz1 rfl
    have hs₀_eq : s₀ = ⟨⟨g₀, fun _ => false⟩, a₀⟩ := rfl
    cases coins
    simp only [HybCoins.mk.injEq, true_and, and_true, coins', hs₀_eq,
      Function.update_self, hzpair, Function.update_idem]
    exact Function.update_eq_self _ _

private noncomputable def keyFlipFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (hj : j < n + C.size) (p : HybCoins C K × K) :
    HybCoins C K × K :=
  if hjn : j < n then
    ({ p.fst with inactKeyIn := Function.update p.fst.inactKeyIn ⟨j, hjn⟩ p.snd },
      p.fst.inactKeyIn ⟨j, hjn⟩)
  else
    keyFlipGateFn C I F tw x j ⟨j - n, by omega⟩ p

private theorem keyFlipFn_pos [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (hj : j < n + C.size) (hjn : j < n) (p : HybCoins C K × K) :
    keyFlipFn C I F tw x j hj p =
      ({ p.fst with inactKeyIn := Function.update p.fst.inactKeyIn ⟨j, hjn⟩ p.snd },
        p.fst.inactKeyIn ⟨j, hjn⟩) := dite_eq_left hjn

private theorem keyFlipFn_neg [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (hj : j < n + C.size) (hjn : ¬ j < n) (p : HybCoins C K × K) :
    keyFlipFn C I F tw x j hj p = keyFlipGateFn C I F tw x j ⟨j - n, by omega⟩ p :=
  dite_eq_right hjn

private noncomputable def keyFlipEquiv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (hj : j < n + C.size) :
    HybCoins C K × K ≃ HybCoins C K × K where
  toFun := keyFlipFn C I F tw x j hj
  invFun := keyFlipFn C I F tw x j hj
  left_inv p := by
    by_cases hjn : j < n
    · simp only [keyFlipFn_pos C I F tw x j hj hjn]
      ext <;> simp [Function.update_idem, Function.update_eq_self]
    · simp only [keyFlipFn_neg C I F tw x j hj hjn]
      exact keyFlipGateFn_inv C I F tw x j ⟨j - n, by omega⟩ hj hjn rfl p
  right_inv p := by
    by_cases hjn : j < n
    · simp only [keyFlipFn_pos C I F tw x j hj hjn]
      ext <;> simp [Function.update_idem, Function.update_eq_self]
    · simp only [keyFlipFn_neg C I F tw x j hj hjn]
      exact keyFlipGateFn_inv C I F tw x j ⟨j - n, by omega⟩ hj hjn rfl p

/-- At stage `j < n + C.size`, the real PRF experiment on `reduction3Step`
reproduces `hybridGame3 ... j`. -/
theorem eval_realExperiment_reduction3Step [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool)
    (j : ℕ) (hj : j < n + C.size) :
    ProbComp.eval (PRF.realExperiment F (reduction3Step C I F tw x D j)) =
      ProbComp.eval (hybridGame3 C I F tw x D j) := by
  have hr : ProbComp.eval (PRF.realExperiment F (reduction3Step C I F tw x D j)) =
      (PMF.uniformOfFintype (HybCoins C K × K)).bind fun p =>
        let coins := p.fst
        let kStar := p.snd
        let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
        let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
          decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
        let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
          let ⟨⟨g, _⟩, a⟩ := s
          if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
          else if target s then some (F kStar (tw s))
          else none
        let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
          if target s then some (F kStar (tw s)) else none
        let hw := hybWire C I F tw x coins slot00
        ProbComp.eval (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j))) := by
    simp only [PRF.realExperiment, reduction3Step, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, pure_bind, run_querySlots]
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (HybCoins C K × K))
      fun p =>
        let coins := p.fst
        let kStar := p.snd
        let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
        let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
          decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
        let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
          let ⟨⟨g, _⟩, a⟩ := s
          if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
          else if target s then some (F kStar (tw s))
          else none
        let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
          if target s then some (F kStar (tw s)) else none
        let hw := hybWire C I F tw x coins slot00
        ProbComp.eval (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j))))
    congr 1; funext coins; congr 1; funext kStar
    have hite : ∀ (b : Bool) (u v : K × Bool),
        (if b = true then some (if b = true then u else v) else none) =
          if b = true then some u else none := fun b _ _ => by cases b <;> rfl
    simp only [hite]
    rfl
  have hhyb : ProbComp.eval (hybridGame3 C I F tw x D j) =
      (PMF.uniformOfFintype (HybCoins C K × K)).bind fun p =>
        ProbComp.eval (D (hybView3 C I F tw x j p.fst)) := by
    simp only [hybridGame3, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hconst :
        ((PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          ProbComp.eval (D (hybView3 C I F tw x j coins))) =
        (PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          (PMF.uniformOfFintype K).bind fun _ =>
            ProbComp.eval (D (hybView3 C I F tw x j coins)) := by
      congr 1; funext coins; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (HybCoins C K × K)) fun p =>
        ProbComp.eval (D (hybView3 C I F tw x j p.fst))
  rw [hr, hhyb]
  have heq_equiv :
      ((PMF.uniformOfFintype (HybCoins C K × K)).bind fun p =>
        ProbComp.eval (D (hybView3 C I F tw x j p.fst))) =
      (PMF.uniformOfFintype (HybCoins C K × K)).bind fun p =>
        ProbComp.eval (D (hybView3 C I F tw x j (keyFlipEquiv C I F tw x j hj p).fst)) :=
    (PMF.uniformOfFintype_bind_equiv (keyFlipEquiv C I F tw x j hj) fun p =>
      ProbComp.eval (D (hybView3 C I F tw x j p.fst))).symm
  rw [heq_equiv]
  congr 1
  funext ⟨coins, kStar⟩
  refine congrArg (fun v => ProbComp.eval (D v)) ?_
  dsimp only
  let coins' := (keyFlipFn C I F tw x j hj (coins, kStar)).fst
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
    decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
  let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
    let ⟨⟨g, _⟩, a⟩ := s
    if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
    else if target s then some (F kStar (tw s))
    else none
  let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
    if target s then some (F kStar (tw s)) else none
  let hw := hybWire C I F tw x coins slot00
  let hw' := hybWire C I F tw x coins' (hybSlot00Over C coins' j)
  let w₀ : Wire n C.size :=
    if hjn : j < n then .input ⟨j, hjn⟩ else .gate ⟨j - n, by omega⟩
  have hw₀_toNat : w₀.toNat = j := by
    by_cases hjn : j < n
    · simp [w₀, hjn, Wire.toNat]
    · simp [w₀, hjn, Wire.toNat]; omega
  have hcoins_in : ∀ i, coins'.actIn i = coins.actIn i ∧ coins'.actKeyIn i = coins.actKeyIn i := by
    intro i
    by_cases hjn : j < n
    · simp [coins', keyFlipFn_pos C I F tw x j hj hjn]
    · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
      split_ifs <;> exact ⟨rfl, rfl⟩
  have hcoins_inact : ∀ i : Fin n, i.val < j → coins'.inactKeyIn i = coins.inactKeyIn i := by
    intro i hi
    by_cases hjn : j < n
    · simp only [coins', keyFlipFn_pos C I F tw x j hj hjn]
      have hne : i ≠ ⟨j, hjn⟩ := fun h => by subst h; simp at hi
      exact Function.update_of_ne hne _ _
    · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
      split_ifs <;> rfl
  have hcoins_gate : ∀ g : Fin C.size, n + g.val < j → coins'.gateKey g = coins.gateKey g := by
    intro g hg
    by_cases hjn : j < n
    · exfalso; omega
    · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
      split_ifs
      · have hne : g ≠ ⟨j - n, by omega⟩ := fun h => by
          rw [h] at hg; simp only at hg; omega
        exact Function.update_of_ne hne _ _
      · rfl
  have hcoins_filler : coins'.filler = coins.filler := by
    by_cases hjn : j < n
    · simp [coins', keyFlipFn_pos C I F tw x j hj hjn]
    · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
      split_ifs <;> rfl
  have hcoins_dec : coins'.decCoin = coins.decCoin := by
    by_cases hjn : j < n
    · simp [coins', keyFlipFn_pos C I F tw x j hj hjn]
    · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
      split_ifs <;> rfl
  have hwPre_eq : ∀ w, w.toNat < j → hw' w = hwPre w := by
    intro w hlt
    refine hybWire_congr_lt C I F tw x coins' coins _ _ j
      (fun i hi => ⟨(hcoins_in i).left, (hcoins_in i).right, hcoins_inact i hi⟩)
      hcoins_gate ?_ w hlt
    intro s hs
    by_cases hjn : j < n
    · simp [coins', keyFlipFn_pos C I F tw x j hj hjn, hybSlot00Over]
    · simp only [hybSlot00Over]
      split_ifs
      · dsimp only [coins']
        rw [keyFlipFn_neg C I F tw x j hj hjn]
        dsimp only [keyFlipGateFn]
        split_ifs
        · rfl
        · have hne : ∀ a₀ : Fin (C.topology.arity ⟨j - n, by omega⟩),
              s ≠ ⟨⟨⟨j - n, by omega⟩, fun _ => false⟩, a₀⟩ := by
            intro a₀ heq
            have h1 : s.fst.fst = ⟨j - n, by omega⟩ :=
              congrArg (fun x : Slot C.topology => x.fst.fst) heq
            rw [h1] at hs
            simp only at hs
            omega
          exact congrArg some (Function.update_of_ne (hne _) _ _)
      · rfl
  have hw_le : ∀ w, w.toNat ≤ j → hw w = hwPre w := by
    intro w hle
    suffices h : ∀ fuel w, wireFuel w ≤ fuel → w.toNat ≤ j → hw w = hwPre w from
      h (wireFuel w) w le_rfl hle
    intro fuel
    induction fuel with
    | zero =>
      intro w hwf _; cases w with
      | input i => rfl
      | gate g => simp [wireFuel] at hwf
    | succ fuel ih =>
      intro w hwf hle
      cases w with
      | input i => rfl
      | gate g =>
        have hin : ∀ a, hw (C.topology.wires g a) = hwPre (C.topology.wires g a) := fun a =>
          ih _ (by have := wireFuel_input_lt C g a; simp only [wireFuel] at hwf; omega)
            (le_of_lt (lt_of_lt_of_le (C.isOrdered_topology g a) hle))
        dsimp only [hw, hwPre]
        rw [hybWire_gate, hybWire_gate]
        dsimp only
        have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
              F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
            ∑ a, if !(hwPre (C.topology.wires g a)).actCol then
              F (hwPre (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins j ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hwPre (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hin a]
          have hlt_a : (C.topology.wires g a).toNat < j :=
            lt_of_lt_of_le (C.isOrdered_topology g a) hle
          simp [slot00, hybSlot00Over, hlt_a]
        have hb : (I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol) =
            I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) +
                (hwPre (C.topology.wires g a)).actCol := by
          congr 1; funext a; rw [hin a]
        rw [hmask, hb]
  have hw₀_eq : (hw w₀).actCol = (hw' w₀).actCol ∧
      (hw w₀).activeKey = (hw' w₀).activeKey ∧
      (hw' w₀).inactiveKey = kStar := by
    by_cases hjn : j < n
    · have hw₀_def : w₀ = .input ⟨j, hjn⟩ := by simp [w₀, hjn]
      rw [hw₀_def]
      simp only [hw, hw', hybWire_input]
      refine ⟨(hcoins_in _).left.symm, (hcoins_in _).right.symm, ?_⟩
      simp only [coins', keyFlipFn_pos C I F tw x j hj hjn, Function.update_self]
    · have hw₀_def : w₀ = .gate ⟨j - n, by omega⟩ := by simp [w₀, hjn]
      let g₀ : Fin C.size := ⟨j - n, by omega⟩
      have hinputs : ∀ a, (C.topology.wires g₀ a).toNat < j := fun a =>
        lt_of_lt_of_eq (C.isOrdered_topology g₀ a) (by simp [g₀]; omega)
      have hslot_g₀ : ∀ a, slot00 ⟨⟨g₀, fun _ => false⟩, a⟩ =
          some (coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩) := fun a => by
        simp [slot00, hinputs a]
      have hslot'_g₀ : ∀ a, hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a⟩ =
          some (coins'.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩) := fun a => by
        simp [hybSlot00Over, hinputs a]
      rw [hw₀_def]
      dsimp only [hw, hw']
      rw [hybWire_gate, hybWire_gate]
      dsimp only
      have hin_hw : ∀ a, hw (C.topology.wires g₀ a) = hwPre (C.topology.wires g₀ a) := fun a =>
        hw_le _ (le_of_lt (hinputs a))
      have hin_hw' : ∀ a, hw' (C.topology.wires g₀ a) = hwPre (C.topology.wires g₀ a) := fun a =>
        hwPre_eq _ (hinputs a)
      have hb_eq :
          (I (C.program.lines g₀).op fun a =>
            C.program.trace I x (C.topology.wires g₀ a) + (hw (C.topology.wires g₀ a)).actCol) =
          I (C.program.lines g₀).op fun a =>
            C.program.trace I x (C.topology.wires g₀ a) +
              (hwPre (C.topology.wires g₀ a)).actCol := by
        congr 1; funext a; rw [hin_hw a]
      have hb'_eq :
          (I (C.program.lines g₀).op fun a =>
            C.program.trace I x (C.topology.wires g₀ a) + (hw' (C.topology.wires g₀ a)).actCol) =
          I (C.program.lines g₀).op fun a =>
            C.program.trace I x (C.topology.wires g₀ a) +
              (hwPre (C.topology.wires g₀ a)).actCol := by
        congr 1; funext a; rw [hin_hw' a]
      by_cases hb : (I (C.program.lines g₀).op fun a =>
            C.program.trace I x (C.topology.wires g₀ a) +
              (hwPre (C.topology.wires g₀ a)).actCol) = C.program.trace I x (.gate g₀)
      · have hzero_eq : coins'.zeroSlot = coins.zeroSlot := by
          dsimp only [coins']
          rw [keyFlipFn_neg C I F tw x j hj hjn]
          dsimp only [keyFlipGateFn]
          rw [dite_eq_left hb]
        have hgk_eq : coins'.gateKey g₀ = kStar := by
          dsimp only [coins']
          rw [keyFlipFn_neg C I F tw x j hj hjn]
          dsimp only [keyFlipGateFn]
          rw [dite_eq_left hb]
          exact Function.update_self _ _ _
        have hmask_eq : (∑ a, if !(hw (C.topology.wires g₀ a)).actCol then
              F (hw (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g₀, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw (C.topology.wires g₀ a)).inactiveKey
                (tw ⟨⟨g₀, fun _ => false⟩, a⟩)) =
            ∑ a, if !(hw' (C.topology.wires g₀ a)).actCol then
              F (hw' (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw' (C.topology.wires g₀ a)).inactiveKey
                (tw ⟨⟨g₀, fun _ => false⟩, a⟩) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hin_hw a, hin_hw' a, hslot_g₀ a, hslot'_g₀ a, hzero_eq]
        rw [hb_eq, hb'_eq, hmask_eq, ite_eq_left hb, ite_eq_left hb]
        exact ⟨rfl, rfl, hgk_eq⟩
      · have hEx := exists_actCol_true_of_b00_ne C I x g₀ (fun w => (hwPre w).actCol) hb
        let a₀ := Classical.choose hEx
        let s₀ : Slot C.topology := ⟨⟨g₀, fun _ => false⟩, a₀⟩
        have hcoins'_neg : coins' = (keyFlipGateFn C I F tw x j g₀ (coins, kStar)).fst := by
          dsimp only [coins']
          rw [keyFlipFn_neg C I F tw x j hj hjn]
        have hgk_eq : coins'.gateKey g₀ = coins.gateKey g₀ := by
          rw [hcoins'_neg]; dsimp only [keyFlipGateFn]; rw [dite_eq_right hb]
        have ha₀_true : (hwPre (C.topology.wires g₀ a₀)).actCol = true :=
          Classical.choose_spec hEx
        have hz_snd : (coins'.zeroSlot s₀).snd = (coins.zeroSlot s₀).snd := by
          rw [hcoins'_neg]; dsimp only [keyFlipGateFn]; rw [dite_eq_right hb]
          change (Function.update coins.zeroSlot s₀ _ s₀).snd = (coins.zeroSlot s₀).snd
          rw [Function.update_self]
        have hz_snd' : (coins'.zeroSlot ⟨⟨g₀, fun _ => false⟩, a₀⟩).snd =
            (coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a₀⟩).snd := hz_snd
        have hz_ne : ∀ a, a ≠ a₀ →
            coins'.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩ =
              coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩ := fun a hane => by
          have hsne : (⟨⟨g₀, fun _ => false⟩, a⟩ : Slot C.topology) ≠ s₀ := fun h =>
            hane (eq_of_heq (Sigma.ext_iff.mp h).right)
          rw [hcoins'_neg]; dsimp only [keyFlipGateFn]; rw [dite_eq_right hb]
          change Function.update coins.zeroSlot s₀ _ ⟨⟨g₀, fun _ => false⟩, a⟩ =
            coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩
          exact Function.update_of_ne hsne _ _
        have hmask2 :
            (∑ a, if !(hw (C.topology.wires g₀ a)).actCol then
              F (hw (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g₀, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw (C.topology.wires g₀ a)).inactiveKey
                (tw ⟨⟨g₀, fun _ => false⟩, a⟩)).snd =
            (∑ a, if !(hw' (C.topology.wires g₀ a)).actCol then
              F (hw' (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw' (C.topology.wires g₀ a)).inactiveKey
                (tw ⟨⟨g₀, fun _ => false⟩, a⟩)).snd := by
          have hsum_snd : ∀ (f : Fin (C.topology.arity g₀) → K × Bool),
              (∑ a, f a).snd = ∑ a, (f a).snd := fun _ => Prod.snd_sum
          rw [hsum_snd, hsum_snd]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hin_hw a, hin_hw' a, hslot_g₀ a, hslot'_g₀ a]
          by_cases ha : a = a₀
          · subst ha; simp only [ha₀_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hz_snd']
          · rw [hz_ne a ha]
        have hmask1 :
            -(∑ a, if !(hw' (C.topology.wires g₀ a)).actCol then
              F (hw' (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw' (C.topology.wires g₀ a)).inactiveKey
                (tw ⟨⟨g₀, fun _ => false⟩, a⟩)).fst = kStar := by
          have hsum_fst : ∀ (s : Finset (Fin (C.topology.arity g₀)))
              (f : Fin (C.topology.arity g₀) → K × Bool),
              (∑ a ∈ s, f a).fst = ∑ a ∈ s, (f a).fst := fun _ _ => Prod.fst_sum
          rw [hsum_fst Finset.univ, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
          have hterm_a₀ :
              (if !(hw' (C.topology.wires g₀ a₀)).actCol then
                  F (hw' (C.topology.wires g₀ a₀)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a₀⟩)
                else match hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a₀⟩ with
                  | some v => v
                  | none => F (hw' (C.topology.wires g₀ a₀)).inactiveKey
                    (tw ⟨⟨g₀, fun _ => false⟩, a₀⟩)).fst =
                -kStar - (∑ a ∈ Finset.univ.erase a₀,
                  if !(hwPre (C.topology.wires g₀ a)).actCol then
                    F (hwPre (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
                  else coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst := by
            rw [hin_hw' a₀, hslot'_g₀ a₀]
            simp only [ha₀_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hcoins'_neg]; dsimp only [keyFlipGateFn]; rw [dite_eq_right hb]
            change (Function.update coins.zeroSlot s₀
              (-kStar - (∑ a ∈ Finset.univ.erase a₀,
                if !(hwPre (C.topology.wires g₀ a)).actCol then
                  F (hwPre (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
                else coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst,
                (coins.zeroSlot s₀).snd) s₀).fst = _
            rw [Function.update_self]
          have hterm_rest :
              (∑ a ∈ Finset.univ.erase a₀,
                (if !(hw' (C.topology.wires g₀ a)).actCol then
                    F (hw' (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
                  else match hybSlot00Over C coins' j ⟨⟨g₀, fun _ => false⟩, a⟩ with
                    | some v => v
                    | none => F (hw' (C.topology.wires g₀ a)).inactiveKey
                      (tw ⟨⟨g₀, fun _ => false⟩, a⟩)).fst) =
                (∑ a ∈ Finset.univ.erase a₀,
                  if !(hwPre (C.topology.wires g₀ a)).actCol then
                    F (hwPre (C.topology.wires g₀ a)).activeKey (tw ⟨⟨g₀, fun _ => false⟩, a⟩)
                  else coins.zeroSlot ⟨⟨g₀, fun _ => false⟩, a⟩).fst := by
            rw [← hsum_fst (Finset.univ.erase a₀)]
            congr 1
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hin_hw' a, hslot'_g₀ a, hz_ne a (Finset.mem_erase.mp ha).left]
          rw [hterm_a₀, hterm_rest]
          abel
        rw [hb_eq, hb'_eq, ite_eq_right hb, ite_eq_right hb]
        exact ⟨congrArg (C.program.trace I x (.gate g₀) + ·) (congrArg (· + _) hmask2),
          hgk_eq.symm, hmask1⟩
  have hw_gt : ∀ w, w ≠ w₀ → hw w = hw' w := by
    intro w hne
    suffices h : ∀ fuel w, wireFuel w ≤ fuel → w ≠ w₀ → hw w = hw' w from
      h (wireFuel w) w le_rfl hne
    intro fuel
    induction fuel with
    | zero =>
      intro w hwf hne
      cases w with
      | input i =>
        by_cases hlt : i.val < j
        · exact (hw_le (.input i) (le_of_lt hlt)).trans (hwPre_eq (.input i) hlt).symm
        · have hne_nat : (Wire.input i : Wire n C.size).toNat ≠ w₀.toNat :=
            fun heq => hne (wire_toNat_injective heq)
          have hin_nat : (Wire.input i : Wire n C.size).toNat = i.val := by simp [Wire.toNat]
          have hgt : j < i.val := by rw [hw₀_toNat, hin_nat] at hne_nat; omega
          simp only [hw, hw', hybWire_input, (hcoins_in i).left, (hcoins_in i).right]
          congr 1
          by_cases hjn : j < n
          · simp only [coins', keyFlipFn_pos C I F tw x j hj hjn]
            have hni : i ≠ ⟨j, hjn⟩ := fun h => by subst h; simp at hgt
            exact (Function.update_of_ne hni _ _).symm
          · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
            split_ifs <;> rfl
      | gate g => simp [wireFuel] at hwf
    | succ fuel ih =>
      intro w hwf hne
      cases w with
      | input i =>
        by_cases hlt : i.val < j
        · exact (hw_le (.input i) (le_of_lt hlt)).trans (hwPre_eq (.input i) hlt).symm
        · have hne_nat : (Wire.input i : Wire n C.size).toNat ≠ w₀.toNat :=
            fun heq => hne (wire_toNat_injective heq)
          have hin_nat : (Wire.input i : Wire n C.size).toNat = i.val := by simp [Wire.toNat]
          have hgt : j < i.val := by rw [hw₀_toNat, hin_nat] at hne_nat; omega
          simp only [hw, hw', hybWire_input, (hcoins_in i).left, (hcoins_in i).right]
          congr 1
          by_cases hjn : j < n
          · simp only [coins', keyFlipFn_pos C I F tw x j hj hjn]
            have hni : i ≠ ⟨j, hjn⟩ := fun h => by subst h; simp at hgt
            exact (Function.update_of_ne hni _ _).symm
          · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
            split_ifs <;> rfl
      | gate g =>
        by_cases hlt : (Wire.gate g : Wire n C.size).toNat < j
        · exact (hw_le (.gate g) (le_of_lt hlt)).trans (hwPre_eq (.gate g) hlt).symm
        · have hne_nat : (Wire.gate g : Wire n C.size).toNat ≠ w₀.toNat :=
            fun heq => hne (wire_toNat_injective heq)
          have hgnat : (Wire.gate g : Wire n C.size).toNat = n + g.val := by simp [Wire.toNat]
          have hgt : j < n + g.val := by rw [hw₀_toNat, hgnat] at hne_nat; rw [hgnat] at hlt; omega
          have hin_col_act : ∀ a,
              (hw (C.topology.wires g a)).actCol = (hw' (C.topology.wires g a)).actCol ∧
              (hw (C.topology.wires g a)).activeKey = (hw' (C.topology.wires g a)).activeKey := by
            intro a
            by_cases ha : C.topology.wires g a = w₀
            · rw [ha]; exact ⟨hw₀_eq.left, hw₀_eq.right.left⟩
            · have hltf : wireFuel (C.topology.wires g a) ≤ fuel := by
                have := wireFuel_input_lt C g a
                simp only [wireFuel] at hwf
                omega
              have heq := ih _ hltf ha
              exact ⟨congrArg HybWire.actCol heq, congrArg HybWire.activeKey heq⟩
          have hgk : coins.gateKey g = coins'.gateKey g := by
            by_cases hjn : j < n
            · simp [coins', keyFlipFn_pos C I F tw x j hj hjn]
            · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
              split_ifs
              · have hne' : g ≠ ⟨j - n, by omega⟩ := fun h => by
                  rw [h] at hgt; simp only at hgt; omega
                exact (Function.update_of_ne hne' _ _).symm
              · rfl
          have hslot_eq : ∀ a,
              (if !(hw (C.topology.wires g a)).actCol then
                  F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
                else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
                  | some v => v
                  | none => F (hw (C.topology.wires g a)).inactiveKey
                    (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
              (if !(hw' (C.topology.wires g a)).actCol then
                  F (hw' (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
                else match hybSlot00Over C coins' j ⟨⟨g, fun _ => false⟩, a⟩ with
                  | some v => v
                  | none => F (hw' (C.topology.wires g a)).inactiveKey
                    (tw ⟨⟨g, fun _ => false⟩, a⟩)) := by
            intro a
            rw [(hin_col_act a).left, (hin_col_act a).right]
            cases hact : (hw' (C.topology.wires g a)).actCol
            · rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, slot00, hybSlot00Over]
              by_cases hlt_in : (C.topology.wires g a).toNat < j
              · simp only [hlt_in, ↓reduceIte]
                by_cases hjn : j < n
                · simp [coins', keyFlipFn_pos C I F tw x j hj hjn]
                · simp only [coins', keyFlipFn_neg C I F tw x j hj hjn, keyFlipGateFn]
                  split_ifs
                  · rfl
                  · have hsne : ∀ a₀ : Fin (C.topology.arity ⟨j - n, by omega⟩),
                        (⟨⟨g, fun _ => false⟩, a⟩ : Slot C.topology) ≠
                          ⟨⟨⟨j - n, by omega⟩, fun _ => false⟩, a₀⟩ := by
                      intro a₀ heq
                      have hge : g = ⟨j - n, by omega⟩ :=
                        congrArg (fun x : Slot C.topology => x.fst.fst) heq
                      rw [hge] at hgt; simp only at hgt; omega
                    exact (Function.update_of_ne (hsne _) _ _).symm
              · simp only [hlt_in, ↓reduceIte]
                by_cases heq_in : C.topology.wires g a = w₀
                · have htoNat : (C.topology.wires g a).toNat = j := by rw [heq_in, hw₀_toNat]
                  have hpre_act : (hwPre (C.topology.wires g a)).actCol = true := by
                    rw [← hw_le _ (le_of_eq htoNat), (hin_col_act a).left, hact]
                  have htgt : target ⟨⟨g, fun _ => false⟩, a⟩ = true := by
                    simp [target, htoNat, hpre_act]
                  simp only [htgt, ↓reduceIte, heq_in, hw₀_eq.right.right]
                · have hne_toNat : (C.topology.wires g a).toNat ≠ j := fun h =>
                    heq_in (wire_toNat_injective (h.trans hw₀_toNat.symm))
                  have htgt : target ⟨⟨g, fun _ => false⟩, a⟩ = false := by
                    simp [target, hne_toNat]
                  have hltf : wireFuel (C.topology.wires g a) ≤ fuel := by
                    have := wireFuel_input_lt C g a
                    simp only [wireFuel] at hwf
                    omega
                  simp only [htgt, Bool.false_eq_true, ↓reduceIte, ih _ hltf heq_in]
          dsimp only [hw, hw']
          rw [hybWire_gate, hybWire_gate]
          dsimp only
          have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
                F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
              else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
                | some v => v
                | none => F (hw (C.topology.wires g a)).inactiveKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
              ∑ a, if !(hw' (C.topology.wires g a)).actCol then
                F (hw' (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
              else match hybSlot00Over C coins' j ⟨⟨g, fun _ => false⟩, a⟩ with
                | some v => v
                | none => F (hw' (C.topology.wires g a)).inactiveKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
            Finset.sum_congr rfl fun a _ => hslot_eq a
          have hb : (I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol) =
              I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) +
                  (hw' (C.topology.wires g a)).actCol := by
            congr 1; funext a; rw [(hin_col_act a).left]
          rw [hmask, hb, hgk]
  have hall_col : ∀ w, (hw w).actCol = (hw' w).actCol := fun w => by
    by_cases h : w = w₀
    · subst h; exact hw₀_eq.left
    · exact congrArg HybWire.actCol (hw_gt w h)
  have hall_act : ∀ w, (hw w).activeKey = (hw' w).activeKey := fun w => by
    by_cases h : w = w₀
    · subst h; exact hw₀_eq.right.left
    · exact congrArg HybWire.activeKey (hw_gt w h)
  have hhidden : isHiddenAt C hwPre j = isHiddenAt C hw' j := by
    funext r
    simp only [isHiddenAt]
    congr 1
    exact propext ⟨fun ⟨a, h1, h2⟩ => ⟨a, by rw [hwPre_eq _ h2]; exact h1, h2⟩,
      fun ⟨a, h1, h2⟩ => ⟨a, by rw [← hwPre_eq _ h2]; exact h1, h2⟩⟩
  change hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j) =
    hybView3Of C I F tw x coins' hw' (fun _ => none) (isHiddenAt C hw' j)
  rw [← hhidden]
  apply View3.ext
  · funext r
    dsimp only [hybView3Of]
    by_cases hhid : isHiddenAt C hwPre j r = true
    · simp only [hhid, ↓reduceIte, hcoins_filler]
    · simp only [hhid, Bool.false_eq_true, ↓reduceIte]
      have hplain : (if (I (C.program.lines r.gate).op fun a =>
              r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
                (hw (C.topology.wires r.gate a)).actCol)) +
              (C.program.trace I x (.gate r.gate) + (hw (.gate r.gate)).actCol) =
            (hw (.gate r.gate)).actCol then (hw (.gate r.gate)).activeKey
          else (hw (.gate r.gate)).inactiveKey) =
          if (I (C.program.lines r.gate).op fun a =>
              r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
                (hw' (C.topology.wires r.gate a)).actCol)) +
              (C.program.trace I x (.gate r.gate) + (hw' (.gate r.gate)).actCol) =
            (hw' (.gate r.gate)).actCol then (hw' (.gate r.gate)).activeKey
          else (hw' (.gate r.gate)).inactiveKey := by
        simp only [hall_col]
        by_cases hwg : Wire.gate r.gate = w₀
        · have hall_match : ∀ a, r.colours a = (hwPre (C.topology.wires r.gate a)).actCol := by
            intro a
            by_contra hne
            have hin_lt : (C.topology.wires r.gate a).toNat < j := by
              rw [← hw₀_toNat, ← hwg]
              exact C.isOrdered_topology r.gate a
            exact hhid (by simp only [isHiddenAt, decide_eq_true_eq]; exact ⟨a, hne, hin_lt⟩)
          have houtVal : (I (C.program.lines r.gate).op fun a =>
              r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
                (hw' (C.topology.wires r.gate a)).actCol)) =
              C.program.trace I x (.gate r.gate) := by
            have harg : (I (C.program.lines r.gate).op fun a =>
                r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
                  (hw' (C.topology.wires r.gate a)).actCol)) =
                I (C.program.lines r.gate).op fun a =>
                  C.program.trace I x ((C.program.lines r.gate).wires a) := by
              congr 1; funext a
              have hin_lt : (C.topology.wires r.gate a).toNat < j := by
                rw [← hw₀_toNat, ← hwg]; exact C.isOrdered_topology r.gate a
              rw [← hall_col, hw_le _ (le_of_lt hin_lt), hall_match a]
              exact bool_add_cancel _ _
            exact harg.trans (Program.lines_eval C.program I x r.gate)
          rw [houtVal, bool_add_left_cancel]
          simp only [↓reduceIte, hall_act]
        · rw [hw_gt (.gate r.gate) hwg]
      have hmask_r : (∑ a, match slotOver ⟨r.toRow, a⟩ with
            | some v => v
            | none => F (if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
                (hw (C.topology.wires r.gate a)).activeKey
              else (hw (C.topology.wires r.gate a)).inactiveKey) (tw ⟨r.toRow, a⟩)) =
          ∑ a, F (if r.colours a = (hw' (C.topology.wires r.gate a)).actCol then
              (hw' (C.topology.wires r.gate a)).activeKey
            else (hw' (C.topology.wires r.gate a)).inactiveKey) (tw ⟨r.toRow, a⟩) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [slotOver]
        by_cases hmatch : r.colours a = (hw' (C.topology.wires r.gate a)).actCol
        · have htgt : target ⟨r.toRow, a⟩ = false := by
            simp only [target, NonZeroRow.toRow, decide_eq_false_iff_not, not_and, not_not]
            intro htoNat
            rw [← hw_le _ (le_of_eq htoNat), hall_col, ← hmatch]
          simp only [htgt, Bool.false_eq_true, ↓reduceIte, ← hall_col, hmatch, hall_act]
        · have hnotlt : ¬ (C.topology.wires r.gate a).toNat < j := by
            intro hlt
            apply hhid
            simp only [isHiddenAt, decide_eq_true_eq]
            exact ⟨a, by rw [← hwPre_eq _ hlt]; exact hmatch, hlt⟩
          by_cases htoNat : (C.topology.wires r.gate a).toNat = j
          · have hw_eq : C.topology.wires r.gate a = w₀ :=
              wire_toNat_injective (htoNat.trans hw₀_toNat.symm)
            have hact_pre : (hwPre (C.topology.wires r.gate a)).actCol =
                (hw' (C.topology.wires r.gate a)).actCol := by
              rw [← hw_le _ (le_of_eq htoNat), hall_col]
            have htgt : target ⟨r.toRow, a⟩ = true := by
              simp only [target, NonZeroRow.toRow, decide_eq_true_eq]
              exact ⟨htoNat, by rw [hact_pre]; exact hmatch⟩
            have hmatch' : r.colours a ≠ (hw' w₀).actCol := by
              rw [← hw_eq]; exact hmatch
            simp only [htgt, ↓reduceIte, hw_eq, hw₀_eq.right.right, ite_eq_right hmatch']
          · have htgt : target ⟨r.toRow, a⟩ = false := by
              simp [target, NonZeroRow.toRow, htoNat]
            have hw_ne : C.topology.wires r.gate a ≠ w₀ := fun h =>
              htoNat (by rw [h, hw₀_toNat])
            simp only [htgt, Bool.false_eq_true, ↓reduceIte, ← hall_col, hw_gt _ hw_ne]
      rw [hmask_r]
      congr 1
      exact Prod.ext hplain (by simp only [hall_col])
  · funext outIdx
    simp only [hybView3Of, hall_col, hcoins_dec]
  · funext i
    simp only [hybView3Of, (hcoins_in i).left, (hcoins_in i).right]
  · simp only [hybView3Of, hcoins_dec]

open Classical in
private noncomputable def idealSwapZeroSlotsFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (p : HybCoins C K × (T → K × Bool)) :
    HybCoins C K × (T → K × Bool) :=
  let coins := p.fst
  let f := p.snd
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let tgt : Slot C.topology → Bool := fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    decide (ρ = (fun _ => false) ∧ (C.topology.wires g a).toNat = j ∧
      (hwPre (C.topology.wires g a)).actCol = true)
  let coins' : HybCoins C K :=
    { coins with zeroSlot := fun s => if tgt s then f (tw s) else coins.zeroSlot s }
  let f' : T → K × Bool := fun t =>
    if h : ∃ s, tw s = t ∧ tgt s then coins.zeroSlot h.choose else f t
  (coins', f')

open Classical in
private noncomputable def idealSwapZeroSlotsEquiv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (htw : Function.Injective tw) (x : Fin n → Bool) (j : ℕ) :
    HybCoins C K × (T → K × Bool) ≃ HybCoins C K × (T → K × Bool) :=
  have hinv : ∀ p, idealSwapZeroSlotsFn C I F tw x j (idealSwapZeroSlotsFn C I F tw x j p) = p := by
    intro ⟨coins, f⟩
    dsimp only [idealSwapZeroSlotsFn]
    let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
    let tgt : Slot C.topology → Bool := fun s =>
      let ⟨⟨g, ρ⟩, a⟩ := s
      decide (ρ = (fun _ => false) ∧ (C.topology.wires g a).toNat = j ∧
        (hwPre (C.topology.wires g a)).actCol = true)
    let coins' : HybCoins C K :=
      { coins with zeroSlot := fun s => if tgt s then f (tw s) else coins.zeroSlot s }
    have hhw : ∀ w, w.toNat < j →
        hybWire C I F tw x coins' (hybSlot00Over C coins' j) w = hwPre w := by
      intro w hlt
      refine hybWire_congr_lt C I F tw x coins' coins _ _ j
        (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ => rfl) ?_ w hlt
      intro s hs
      let ⟨⟨g, _⟩, a⟩ := s
      simp only [hybSlot00Over]
      split_ifs with hlt_in
      · have hord := C.isOrdered_topology g a
        have hne_toNat : (C.topology.wires g a).toNat ≠ j := by
          simp only [Wire.toNat] at hs hord; omega
        have htgt : tgt ⟨⟨g, _⟩, a⟩ = false := by simp [tgt, hne_toNat]
        simp [coins', htgt]
      · rfl
    have htgt_eq :
        (fun s : Slot C.topology =>
          let ⟨⟨g, ρ⟩, a⟩ := s
          decide (ρ = (fun _ => false) ∧ (C.topology.wires g a).toNat = j ∧
            (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
              (C.topology.wires g a)).actCol = true)) = tgt := by
      funext ⟨⟨g, ρ⟩, a⟩
      dsimp only [tgt]
      by_cases hj' : (C.topology.wires g a).toNat = j
      · have hcongr_j :
            hybWire C I F tw x coins' (hybSlot00Over C coins' j) (C.topology.wires g a) =
              hwPre (C.topology.wires g a) := by
          cases hwire : C.topology.wires g a with
          | input i => rfl
          | gate g' =>
            dsimp only [hwPre]
            rw [hybWire_gate, hybWire_gate]
            dsimp only
            have hlt_in : ∀ a', (C.topology.wires g' a').toNat < j := fun a' =>
              lt_of_lt_of_eq (C.isOrdered_topology g' a') (by rw [hwire] at hj'; exact hj')
            have hslot_eq : ∀ a',
                (if !(hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                    (C.topology.wires g' a')).actCol then
                  F (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                    (C.topology.wires g' a')).activeKey (tw ⟨⟨g', fun _ => false⟩, a'⟩)
                else match hybSlot00Over C coins' j ⟨⟨g', fun _ => false⟩, a'⟩ with
                  | some v => v
                  | none => F (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                    (C.topology.wires g' a')).inactiveKey
                    (tw ⟨⟨g', fun _ => false⟩, a'⟩)) =
                (if !(hybWire C I F tw x coins (hybSlot00Over C coins j)
                    (C.topology.wires g' a')).actCol then
                  F (hybWire C I F tw x coins (hybSlot00Over C coins j)
                    (C.topology.wires g' a')).activeKey (tw ⟨⟨g', fun _ => false⟩, a'⟩)
                else match hybSlot00Over C coins j ⟨⟨g', fun _ => false⟩, a'⟩ with
                  | some v => v
                  | none => F (hybWire C I F tw x coins (hybSlot00Over C coins j)
                    (C.topology.wires g' a')).inactiveKey
                    (tw ⟨⟨g', fun _ => false⟩, a'⟩)) := fun a' => by
              rw [hhw _ (hlt_in a')]
              simp only [hybSlot00Over, hlt_in a', ↓reduceIte]
              have hne_toNat : (C.topology.wires g' a').toNat ≠ j := ne_of_lt (hlt_in a')
              have htgt : tgt ⟨⟨g', fun _ => false⟩, a'⟩ = false := by simp [tgt, hne_toNat]
              dsimp only [hwPre]
              simp [coins', htgt]
            have hmask : (∑ a', _) = ∑ a', _ := Finset.sum_congr rfl fun a' _ => hslot_eq a'
            have hb : (I (C.program.lines g').op fun a' =>
                  C.program.trace I x (C.topology.wires g' a') +
                    (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                      (C.topology.wires g' a')).actCol) =
                I (C.program.lines g').op fun a' =>
                  C.program.trace I x (C.topology.wires g' a') +
                    (hybWire C I F tw x coins (hybSlot00Over C coins j)
                      (C.topology.wires g' a')).actCol := by
              refine congrArg (I (C.program.lines g').op)
                (funext fun a' : Fin (C.topology.arity g') => ?_)
              rw [hhw _ (hlt_in a')]
            rw [hmask, hb]
        rw [hcongr_j]
      · simp [hj']
    have hzero :
        (fun s : Slot C.topology =>
          let hwPre' := hybWire C I F tw x coins' (hybSlot00Over C coins' j)
          let tgt' :=
            let ⟨⟨g, ρ⟩, a⟩ := s
            decide (ρ = (fun _ => false) ∧ (C.topology.wires g a).toNat = j ∧
              (hwPre' (C.topology.wires g a)).actCol = true)
          if tgt' = true then
            if h : ∃ s', tw s' = tw s ∧ tgt s' = true then coins.zeroSlot h.choose else f (tw s)
          else coins'.zeroSlot s) = coins.zeroSlot := by
      funext s
      have hs_eq := congrFun htgt_eq s
      dsimp only at hs_eq ⊢
      rw [hs_eq]
      by_cases hs : tgt s = true
      · have hex : ∃ s', tw s' = tw s ∧ tgt s' = true := ⟨s, rfl, hs⟩
        have hch : hex.choose = s := htw hex.choose_spec.left
        simp [hs, hex, hch]
      · simp [hs, coins']
    have hf :
        (fun t =>
          let hwPre' := hybWire C I F tw x coins' (hybSlot00Over C coins' j)
          let tgt' := fun s : Slot C.topology =>
            let ⟨⟨g, ρ⟩, a⟩ := s
            decide (ρ = (fun _ => false) ∧ (C.topology.wires g a).toNat = j ∧
              (hwPre' (C.topology.wires g a)).actCol = true)
          if h : ∃ s, tw s = t ∧ tgt' s = true then coins'.zeroSlot h.choose
          else if h' : ∃ s, tw s = t ∧ tgt s = true then coins.zeroSlot h'.choose
          else f t) = f := by
      funext t
      dsimp only
      have htgt'_val : ∀ s : Slot C.topology,
          decide ((s.fst.snd = fun _ => false) ∧ (C.topology.wires s.fst.fst s.snd).toNat = j ∧
            (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
              (C.topology.wires s.fst.fst s.snd)).actCol = true) = tgt s :=
        fun s => by simpa using congrFun htgt_eq s
      by_cases hex : ∃ s, tw s = t ∧ tgt s = true
      · have hex' : ∃ s : Slot C.topology, tw s = t ∧
            decide ((s.fst.snd = fun _ => false) ∧ (C.topology.wires s.fst.fst s.snd).toNat = j ∧
              (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                (C.topology.wires s.fst.fst s.snd)).actCol = true) = true := by
          rcases hex with ⟨s, hs1, hs2⟩
          exact ⟨s, hs1, by rw [htgt'_val s]; exact hs2⟩
        rw [dite_eq_left hex']
        have hch_tw : tw hex'.choose = t := hex'.choose_spec.left
        have hch_tgt : tgt hex'.choose = true := by
          rw [← htgt'_val hex'.choose]
          exact hex'.choose_spec.right
        dsimp only [coins']
        rw [ite_eq_left hch_tgt, hch_tw]
      · have hnot' : ¬ ∃ s : Slot C.topology, tw s = t ∧
            decide ((s.fst.snd = fun _ => false) ∧ (C.topology.wires s.fst.fst s.snd).toNat = j ∧
              (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                (C.topology.wires s.fst.fst s.snd)).actCol = true) = true := by
          rintro ⟨s, hs1, hs2⟩
          exact hex ⟨s, hs1, by rw [← htgt'_val s]; exact hs2⟩
        rw [dite_eq_right hnot', dite_eq_right hex]
    refine Prod.ext ?_ hf
    cases coins
    simp only [HybCoins.mk.injEq, true_and, and_true]
    exact hzero
  { toFun := idealSwapZeroSlotsFn C I F tw x j
    invFun := idealSwapZeroSlotsFn C I F tw x j
    left_inv := hinv
    right_inv := hinv }

private theorem NonZeroRow.toRow_ne_zero {τ : Circuit.Topology n m s}
    (r : NonZeroRow τ) (g : Fin s) : r.toRow ≠ ⟨g, fun _ => false⟩ := by
  intro h
  cases r with
  | mk g' c' hn =>
    simp only [NonZeroRow.toRow, Sigma.mk.inj_iff] at h
    rcases h with ⟨h1, h2⟩
    subst h1
    exact hn (eq_of_heq h2)

private theorem NonZeroRow.toRow_injective {τ : Circuit.Topology n m s} :
    Function.Injective (NonZeroRow.toRow : NonZeroRow τ → Row τ) := by
  intro r₁ r₂ h
  cases r₁
  cases r₂
  simp only [NonZeroRow.toRow, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hc⟩
  congr 1
  exact eq_of_heq hc

private theorem hybWire_congr_00 [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins₁ coins₂ : HybCoins C K)
    (s₁ s₂ : Slot C.topology → Option (K × Bool))
    (hIn : coins₁.actIn = coins₂.actIn ∧ coins₁.actKeyIn = coins₂.actKeyIn ∧
      coins₁.inactKeyIn = coins₂.inactKeyIn)
    (hGate : coins₁.gateKey = coins₂.gateKey)
    (hSlot : ∀ g a, s₁ ⟨⟨g, fun _ => false⟩, a⟩ = s₂ ⟨⟨g, fun _ => false⟩, a⟩) :
    hybWire C I F tw x coins₁ s₁ = hybWire C I F tw x coins₂ s₂ := by
  funext w
  suffices h : ∀ fuel w, wireFuel w ≤ fuel →
      hybWire C I F tw x coins₁ s₁ w = hybWire C I F tw x coins₂ s₂ w from
    h (wireFuel w) w le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro w hwf
    cases w with
    | input i => simp only [hybWire_input, hIn.left, hIn.right.left, hIn.right.right]
    | gate g => simp [wireFuel] at hwf
  | succ fuel ih =>
    intro w hwf
    cases w with
    | input i => simp only [hybWire_input, hIn.left, hIn.right.left, hIn.right.right]
    | gate g =>
      have hin : ∀ a, hybWire C I F tw x coins₁ s₁ (C.topology.wires g a) =
          hybWire C I F tw x coins₂ s₂ (C.topology.wires g a) := by
        intro a
        have hltf : wireFuel (C.topology.wires g a) ≤ fuel := by
          have := wireFuel_input_lt C g a
          simp only [wireFuel] at hwf
          omega
        exact ih _ hltf
      rw [hybWire_gate, hybWire_gate]
      dsimp only
      have hmask : (∑ a, if !(hybWire C I F tw x coins₁ s₁
            (C.topology.wires g a)).actCol then
            F (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match s₁ ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).inactiveKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
          ∑ a, if !(hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).actCol then
            F (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩)
          else match s₂ ⟨⟨g, fun _ => false⟩, a⟩ with
            | some v => v
            | none => F (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).inactiveKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
        Finset.sum_congr rfl fun a _ => by rw [hin a, hSlot g a]
      have hb : (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins₁ s₁ (C.topology.wires g a)).actCol) =
          I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hybWire C I F tw x coins₂ s₂ (C.topology.wires g a)).actCol := by
        congr 1; funext a; rw [hin a]
      simp only [hmask, hb, hGate]

private noncomputable def rowWitness [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (coins : HybCoins C K) (r : NonZeroRow C.topology) :
    Option (Fin (C.topology.arity r.gate)) :=
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  if h : isHiddenAt C hwPre j r = false ∧ isHiddenAt C hwPre (j + 1) r = true then
    have hEx : ∃ a, r.colours a ≠ (hwPre (C.topology.wires r.gate a)).actCol ∧
        (C.topology.wires r.gate a).toNat = j := by
      have h1 : ∃ a, r.colours a ≠ (hwPre (C.topology.wires r.gate a)).actCol ∧
          (C.topology.wires r.gate a).toNat < j + 1 := by
        simpa [isHiddenAt] using h.right
      rcases h1 with ⟨a, ha1, ha2⟩
      have hnotlt : ¬ (C.topology.wires r.gate a).toNat < j := fun hlt => by
        have : isHiddenAt C hwPre j r = true := by
          simp only [isHiddenAt, decide_eq_true_eq]
          exact ⟨a, ha1, hlt⟩
        rw [h.left] at this
        exact Bool.false_ne_true this
      exact ⟨a, ha1, by omega⟩
    some (Classical.choose hEx)
  else none

private noncomputable def rowRest [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (coins : HybCoins C K) (f : T → K × Bool)
    (r : NonZeroRow C.topology) (a₀ : Fin (C.topology.arity r.gate)) : K × Bool :=
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
    decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
  let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
    let ⟨⟨g, _⟩, a⟩ := s
    if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
    else if target s then some (f (tw s))
    else none
  let hw := hybWire C I F tw x coins slot00
  let trace := C.program.trace I x
  let inPerm a := trace (C.topology.wires r.gate a) + (hw (C.topology.wires r.gate a)).actCol
  let outVal := I (C.program.lines r.gate).op fun a => r.colours a + inPerm a
  let outCol := outVal + (trace (.gate r.gate) + (hw (.gate r.gate)).actCol)
  let outKey :=
    if outCol = (hw (.gate r.gate)).actCol then (hw (.gate r.gate)).activeKey
    else (hw (.gate r.gate)).inactiveKey
  let restMask := ∑ a ∈ Finset.univ.erase a₀,
    if target ⟨r.toRow, a⟩ then f (tw ⟨r.toRow, a⟩)
    else
      let key :=
        if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
          (hw (C.topology.wires r.gate a)).activeKey
        else (hw (C.topology.wires r.gate a)).inactiveKey
      F key (tw ⟨r.toRow, a⟩)
  (outKey, outCol) + restMask

private theorem bool_add_right_cancel (a b : Bool) : a + b + b = a := by
  cases a <;> cases b <;> rfl

private theorem rowWitness_snd_eq [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (coins : HybCoins C K)
    {r₁ r₂ : NonZeroRow C.topology} {a₁ : Fin (C.topology.arity r₁.gate)}
    {a₂ : Fin (C.topology.arity r₂.gate)} (hr : r₁ = r₂)
    (hw1 : rowWitness C I F tw x j coins r₁ = some a₁)
    (hw2 : rowWitness C I F tw x j coins r₂ = some a₂) :
    HEq a₁ a₂ := by
  subst hr
  exact heq_of_eq (Option.some.inj (hw1.symm.trans hw2))

private theorem slot_snd_eq (C : Circuit σ n m)
    {r₁ r₂ : NonZeroRow C.topology} {a₁ : Fin (C.topology.arity r₁.gate)}
    {a₂ : Fin (C.topology.arity r₂.gate)} (hr : r₁ = r₂)
    (hs : (⟨r₁.toRow, a₁⟩ : Slot C.topology) = ⟨r₂.toRow, a₂⟩) :
    HEq a₁ a₂ := by
  subst hr
  exact (Sigma.ext_iff.mp hs).right

private noncomputable def fillerShiftSub [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (coins : HybCoins C K) (f : T → K × Bool)
    (r : NonZeroRow C.topology) (a : Fin (C.topology.arity r.gate)) : K × Bool :=
  let d := rowRest C I F tw x j coins f r a
  let fl := coins.filler r
  (fl.fst - d.fst, fl.snd + d.snd)

private theorem fillerShiftSub_congr [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (coins : HybCoins C K) (f : T → K × Bool)
    {r₁ r₂ : NonZeroRow C.topology} {a₁ : Fin (C.topology.arity r₁.gate)}
    {a₂ : Fin (C.topology.arity r₂.gate)} (hr : r₁ = r₂) (ha : HEq a₁ a₂) :
    fillerShiftSub C I F tw x j coins f r₁ a₁ = fillerShiftSub C I F tw x j coins f r₂ a₂ := by
  subst hr
  cases eq_of_heq ha
  rfl

open Classical in
private noncomputable def idealShiftFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (j : ℕ) (p : HybCoins C K × (T → K × Bool)) :
    HybCoins C K × (T → K × Bool) :=
  let coins := p.fst
  let f := p.snd
  let filler' : NonZeroRow C.topology → K × Bool := fun r =>
    match rowWitness C I F tw x j coins r with
    | some a₀ =>
      let d := rowRest C I F tw x j coins f r a₀
      let v := f (tw ⟨r.toRow, a₀⟩)
      (v.fst + d.fst, v.snd + d.snd)
    | none => coins.filler r
  let f' : T → K × Bool := fun t =>
    if h : ∃ r a₀, rowWitness C I F tw x j coins r = some a₀ ∧ tw ⟨r.toRow, a₀⟩ = t then
      let r := h.choose
      let a₀ := h.choose_spec.choose
      let d := rowRest C I F tw x j coins f r a₀
      let fl := coins.filler r
      (fl.fst - d.fst, fl.snd + d.snd)
    else f t
  ({ coins with filler := filler' }, f')

open Classical in
private noncomputable def idealShiftFillerRowsEquiv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (htw : Function.Injective tw) (x : Fin n → Bool) (j : ℕ) :
    HybCoins C K × (T → K × Bool) ≃ HybCoins C K × (T → K × Bool) :=
  have hinv : ∀ p, idealShiftFn C I F tw x j (idealShiftFn C I F tw x j p) = p := by
    intro ⟨coins, f⟩
    dsimp only [idealShiftFn]
    let coins' : HybCoins C K :=
      { coins with
        filler := fun r => match rowWitness C I F tw x j coins r with
          | some a₀ =>
            let d := rowRest C I F tw x j coins f r a₀
            let v := f (tw ⟨r.toRow, a₀⟩)
            (v.fst + d.fst, v.snd + d.snd)
          | none => coins.filler r }
    let f' : T → K × Bool := fun t =>
      if h : ∃ r a₀, rowWitness C I F tw x j coins r = some a₀ ∧ tw ⟨r.toRow, a₀⟩ = t then
        let r := h.choose
        let a₀ := h.choose_spec.choose
        let d := rowRest C I F tw x j coins f r a₀
        let fl := coins.filler r
        (fl.fst - d.fst, fl.snd + d.snd)
      else f t
    have hhwPre_eq : hybWire C I F tw x coins' (hybSlot00Over C coins' j) =
        hybWire C I F tw x coins (hybSlot00Over C coins j) :=
      hybWire_congr_00 C I F tw x coins' coins _ _ ⟨rfl, rfl, rfl⟩ rfl fun _ _ => rfl
    have hwit_eq : rowWitness C I F tw x j coins' = rowWitness C I F tw x j coins := by
      funext r
      simp only [rowWitness, hhwPre_eq]
    have hf_non00 : ∀ g a, f' (tw ⟨⟨g, fun _ => false⟩, a⟩) = f (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
      intro g a
      dsimp only [f']
      by_cases hex : ∃ r a₀, rowWitness C I F tw x j coins r = some a₀ ∧
          tw ⟨r.toRow, a₀⟩ = tw ⟨⟨g, fun _ => false⟩, a⟩
      · exfalso
        have hslot := htw hex.choose_spec.choose_spec.right
        have hrow : hex.choose.toRow = ⟨g, fun _ => false⟩ := congrArg Sigma.fst hslot
        exact absurd hrow (NonZeroRow.toRow_ne_zero _ _)
      · exact dite_eq_right hex
    have hrest_eq : ∀ r a₀, rowWitness C I F tw x j coins r = some a₀ →
        rowRest C I F tw x j coins' f' r a₀ = rowRest C I F tw x j coins f r a₀ := by
      intro r a₀ hwit
      dsimp only [rowRest]
      let slot' : Slot C.topology → Option (K × Bool) := fun s =>
        let ⟨⟨g, ρ⟩, a⟩ := s
        if (C.topology.wires g a).toNat < j then some (coins'.zeroSlot s)
        else if decide ((C.topology.wires g a).toNat = j ∧
            ρ a ≠ (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
              (C.topology.wires g a)).actCol) then some (f' (tw s))
        else none
      let slot : Slot C.topology → Option (K × Bool) := fun s =>
        let ⟨⟨g, ρ⟩, a⟩ := s
        if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
        else if decide ((C.topology.wires g a).toNat = j ∧
            ρ a ≠ (hybWire C I F tw x coins (hybSlot00Over C coins j)
              (C.topology.wires g a)).actCol) then some (f (tw s))
        else none
      let hw' := hybWire C I F tw x coins' slot'
      let hw := hybWire C I F tw x coins slot
      have hhw_eq : hw' = hw := by
        refine hybWire_congr_00 C I F tw x coins' coins _ _ ⟨rfl, rfl, rfl⟩ rfl ?_
        intro g a
        simp only [slot', slot, hhwPre_eq]
        by_cases h1 : (C.topology.wires g a).toNat < j
        · simp [h1, coins']
        · by_cases h2 : (C.topology.wires g a).toNat = j ∧
              (hybWire C I F tw x coins (hybSlot00Over C coins j)
                (C.topology.wires g a)).actCol = true
          · simp [h2.left, h2.right, hf_non00 g a]
          · simp [h1, h2]
      have houtVal : (I (C.program.lines r.gate).op fun a => r.colours a +
            (C.program.trace I x (C.topology.wires r.gate a) +
              (hw' (C.topology.wires r.gate a)).actCol)) =
          I (C.program.lines r.gate).op fun a => r.colours a +
            (C.program.trace I x (C.topology.wires r.gate a) +
              (hw (C.topology.wires r.gate a)).actCol) := by
        congr 1; funext a; rw [hhw_eq]
      have hg_eq : hw' (.gate r.gate) = hw (.gate r.gate) := congrFun hhw_eq (.gate r.gate)
      have hplain :
          (if (I (C.program.lines r.gate).op fun a => r.colours a +
                (C.program.trace I x (C.topology.wires r.gate a) +
                  (hw' (C.topology.wires r.gate a)).actCol)) +
                (C.program.trace I x (.gate r.gate) + (hw' (.gate r.gate)).actCol) =
              (hw' (.gate r.gate)).actCol then (hw' (.gate r.gate)).activeKey
            else (hw' (.gate r.gate)).inactiveKey,
            (I (C.program.lines r.gate).op fun a => r.colours a +
                (C.program.trace I x (C.topology.wires r.gate a) +
                  (hw' (C.topology.wires r.gate a)).actCol)) +
                (C.program.trace I x (.gate r.gate) + (hw' (.gate r.gate)).actCol)) =
          (if (I (C.program.lines r.gate).op fun a => r.colours a +
                (C.program.trace I x (C.topology.wires r.gate a) +
                  (hw (C.topology.wires r.gate a)).actCol)) +
                (C.program.trace I x (.gate r.gate) + (hw (.gate r.gate)).actCol) =
              (hw (.gate r.gate)).actCol then (hw (.gate r.gate)).activeKey
            else (hw (.gate r.gate)).inactiveKey,
            (I (C.program.lines r.gate).op fun a => r.colours a +
                (C.program.trace I x (C.topology.wires r.gate a) +
                  (hw (C.topology.wires r.gate a)).actCol)) +
                (C.program.trace I x (.gate r.gate) + (hw (.gate r.gate)).actCol)) := by
        rw [houtVal, hg_eq]
      change Prod.mk _ _ + _ = Prod.mk _ _ + _
      rw [hplain]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).left
      have hhw_s : hybWire C I F tw x coins' (fun s =>
          if (C.topology.wires s.fst.fst s.snd).toNat < j then some (coins'.zeroSlot s)
          else if decide ((C.topology.wires s.fst.fst s.snd).toNat = j ∧ s.fst.snd s.snd ≠
              (hybWire C I F tw x coins' (hybSlot00Over C coins' j)
                (C.topology.wires s.fst.fst s.snd)).actCol) = true then
            some (f' (tw s))
          else none) = hw := hhw_eq
      have hhw_r : hybWire C I F tw x coins (fun s =>
          if (C.topology.wires s.fst.fst s.snd).toNat < j then some (coins.zeroSlot s)
          else if decide ((C.topology.wires s.fst.fst s.snd).toNat = j ∧ s.fst.snd s.snd ≠
              (hybWire C I F tw x coins (hybSlot00Over C coins j)
                (C.topology.wires s.fst.fst s.snd)).actCol) = true then
            some (f (tw s))
          else none) = hw := rfl
      rw [hhw_s, hhw_r]
      simp only [NonZeroRow.toRow, hhwPre_eq]
      by_cases htgt : decide ((C.topology.wires r.gate a).toNat = j ∧
          r.colours a ≠ (hybWire C I F tw x coins (hybSlot00Over C coins j)
            (C.topology.wires r.gate a)).actCol) = true
      · simp only [htgt, ↓reduceIte]
        dsimp only [f']
        by_cases hex : ∃ r' a₀', rowWitness C I F tw x j coins r' = some a₀' ∧
            tw ⟨r'.toRow, a₀'⟩ = tw ⟨⟨r.gate, r.colours⟩, a⟩
        · exfalso
          have hslot : (⟨hex.choose.toRow, hex.choose_spec.choose⟩ : Slot C.topology) =
              ⟨r.toRow, a⟩ := htw hex.choose_spec.choose_spec.right
          have hr_eq : hex.choose = r :=
            NonZeroRow.toRow_injective (congrArg Sigma.fst hslot)
          have ha₀_heq : HEq hex.choose_spec.choose a₀ :=
            rowWitness_snd_eq C I F tw x j coins hr_eq hex.choose_spec.choose_spec.left hwit
          have hfin_heq : HEq hex.choose_spec.choose a := slot_snd_eq C hr_eq hslot
          exact hane (eq_of_heq (hfin_heq.symm.trans ha₀_heq))
        · rw [dite_eq_right hex]
          split_ifs <;> first | rfl | contradiction
      · split_ifs <;> first | rfl | contradiction
    have hfiller_inv : (fun r => match rowWitness C I F tw x j coins' r with
          | some a₀ =>
            let d := rowRest C I F tw x j coins' f' r a₀
            let v := f' (tw ⟨r.toRow, a₀⟩)
            (v.fst + d.fst, v.snd + d.snd)
          | none => coins'.filler r) = coins.filler := by
      funext r
      rw [hwit_eq]
      cases hwit : rowWitness C I F tw x j coins r with
      | none => simp [coins', hwit]
      | some a₀ =>
        dsimp only
        have hex : ∃ r' a₀', rowWitness C I F tw x j coins r' = some a₀' ∧
            tw ⟨r'.toRow, a₀'⟩ = tw ⟨r.toRow, a₀⟩ := ⟨r, a₀, hwit, rfl⟩
        have hslot : (⟨hex.choose.toRow, hex.choose_spec.choose⟩ : Slot C.topology) =
            ⟨r.toRow, a₀⟩ := htw hex.choose_spec.choose_spec.right
        have hr_eq : hex.choose = r :=
          NonZeroRow.toRow_injective (congrArg Sigma.fst hslot)
        have ha₀_heq : HEq hex.choose_spec.choose a₀ :=
          rowWitness_snd_eq C I F tw x j coins hr_eq hex.choose_spec.choose_spec.left hwit
        have hf'_val : f' (tw ⟨r.toRow, a₀⟩) =
            fillerShiftSub C I F tw x j coins f r a₀ := by
          dsimp only [f']
          rw [dite_eq_left hex]
          exact fillerShiftSub_congr C I F tw x j coins f hr_eq ha₀_heq
        rw [hf'_val, hrest_eq r a₀ hwit]
        dsimp only [fillerShiftSub]
        ext <;> simp [sub_add_cancel, bool_add_right_cancel]
    refine Prod.ext ?_ ?_
    · cases coins
      simp only [HybCoins.mk.injEq, true_and, and_true]
      exact hfiller_inv
    · funext t
      change (if h : ∃ r a₀, rowWitness C I F tw x j coins' r = some a₀ ∧
            tw ⟨r.toRow, a₀⟩ = t then
          let r := h.choose
          let a₀ := h.choose_spec.choose
          let d := rowRest C I F tw x j coins' f' r a₀
          let fl := coins'.filler r
          (fl.fst - d.fst, fl.snd + d.snd)
        else f' t) = f t
      by_cases hex' : ∃ r a₀, rowWitness C I F tw x j coins' r = some a₀ ∧ tw ⟨r.toRow, a₀⟩ = t
      · rw [dite_eq_left hex']
        let r := hex'.choose
        let a₀ : Fin (C.topology.arity r.gate) := hex'.choose_spec.choose
        have hwit' : rowWitness C I F tw x j coins' r = some a₀ := hex'.choose_spec.choose_spec.left
        have hwit : rowWitness C I F tw x j coins r = some a₀ := by
          rw [← hwit_eq]; exact hwit'
        have htw_eq : tw ⟨r.toRow, a₀⟩ = t := hex'.choose_spec.choose_spec.right
        have hc' : (match rowWitness C I F tw x j coins r with
            | some a₀ =>
              let d := rowRest C I F tw x j coins f r a₀
              let v := f (tw ⟨r.toRow, a₀⟩)
              (v.fst + d.fst, v.snd + d.snd)
            | none => coins.filler r) =
            ((f t).fst + (rowRest C I F tw x j coins f r a₀).fst,
              (f t).snd + (rowRest C I F tw x j coins f r a₀).snd) := by
          simp [hwit, htw_eq]
        dsimp only [coins']
        rw [hc', hrest_eq r a₀ hwit]
        ext <;> simp [add_sub_cancel_right, bool_add_right_cancel]
      · rw [dite_eq_right hex']
        have hex : ¬ ∃ r a₀, rowWitness C I F tw x j coins r = some a₀ ∧ tw ⟨r.toRow, a₀⟩ = t := by
          rintro ⟨r, a₀, h1, h2⟩
          exact hex' ⟨r, a₀, by rw [hwit_eq]; exact h1, h2⟩
        dsimp only [f']
        rw [dite_eq_right hex]
  { toFun := idealShiftFn C I F tw x j
    invFun := idealShiftFn C I F tw x j
    left_inv := hinv
    right_inv := hinv }

private lemma prod_add_sub_add_cancel [AddCommGroup K] (x y z : K × Bool) :
    x + ((y.fst - (x + z).fst, y.snd + (x + z).snd) + z) = y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  rcases z with ⟨z1, z2⟩
  ext
  · change x1 + (y1 - (x1 + z1) + z1) = y1
    abel
  · change x2 + (y2 + (x2 + z2) + z2) = y2
    cases x2 <;> cases y2 <;> cases z2 <;> rfl

private lemma hybView3Of_table_hidden [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins : HybCoins C K) (hw : Wire n C.size → HybWire K)
    (slotOver : Slot C.topology → Option (K × Bool))
    (hidden : NonZeroRow C.topology → Bool) (r : NonZeroRow C.topology)
    (h : hidden r = true) :
    (hybView3Of C I F tw x coins hw slotOver hidden).table r = coins.filler r := by
  dsimp only [hybView3Of]
  exact ite_eq_left h

private lemma hybView3Of_table_eq [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins1 coins2 : HybCoins C K) (hw : Wire n C.size → HybWire K)
    (slotOver1 slotOver2 : Slot C.topology → Option (K × Bool))
    (hidden1 hidden2 : NonZeroRow C.topology → Bool) (r : NonZeroRow C.topology)
    (h1 : hidden1 r = false) (h2 : hidden2 r = false)
    (hmask : ∀ a : Fin (C.topology.arity r.gate),
      slotOver1 ⟨r.toRow, a⟩ = slotOver2 ⟨r.toRow, a⟩) :
    (hybView3Of C I F tw x coins1 hw slotOver1 hidden1).table r =
      (hybView3Of C I F tw x coins2 hw slotOver2 hidden2).table r := by
  dsimp only [hybView3Of]
  refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp h1)) ?_
  refine Eq.trans ?_ (ite_eq_right (Bool.eq_false_iff.mp h2)).symm
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [hmask a]

private lemma hybView3Of_table_shift [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins1 coins2 coins : HybCoins C K) (f : T → K × Bool)
    (j : ℕ) (r : NonZeroRow C.topology) (a₀ : Fin (C.topology.arity r.gate))
    (slotOver1 slotOver2 : Slot C.topology → Option (K × Bool))
    (hidden1 hidden2 : NonZeroRow C.topology → Bool)
    (h1 : hidden1 r = false) (h2 : hidden2 r = true)
    (hcoins2 : coins2.filler r = coins.filler r)
    (hmask :
      let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
      let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
        decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
      let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
        let ⟨⟨g, _⟩, a⟩ := s
        if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
        else if target s then some (f (tw s))
        else none
      let hw := hybWire C I F tw x coins slot00
      (∑ a : Fin (C.topology.arity r.gate),
        match slotOver1 ⟨r.toRow, a⟩ with
        | some v => v
        | none => F (if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
            (hw (C.topology.wires r.gate a)).activeKey
          else (hw (C.topology.wires r.gate a)).inactiveKey) (tw ⟨r.toRow, a⟩)) =
      fillerShiftSub C I F tw x j coins f r a₀ +
        ∑ a ∈ Finset.univ.erase a₀,
          if target ⟨r.toRow, a⟩ then f (tw ⟨r.toRow, a⟩)
          else F (if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
              (hw (C.topology.wires r.gate a)).activeKey
            else (hw (C.topology.wires r.gate a)).inactiveKey) (tw ⟨r.toRow, a⟩)) :
    let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
    let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
      decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
    let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
      let ⟨⟨g, _⟩, a⟩ := s
      if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
      else if target s then some (f (tw s))
      else none
    let hw := hybWire C I F tw x coins slot00
    (hybView3Of C I F tw x coins1 hw slotOver1 hidden1).table r =
      (hybView3Of C I F tw x coins2 hw slotOver2 hidden2).table r := by
  dsimp only [hybView3Of]
  refine Eq.trans (ite_eq_right (Bool.eq_false_iff.mp h1)) ?_
  refine Eq.trans ?_ (ite_eq_left h2).symm
  refine Eq.trans (congrArg (_ + ·) hmask) ?_
  refine Eq.trans ?_ hcoins2.symm
  dsimp only [fillerShiftSub, rowRest]
  exact prod_add_sub_add_cancel _ _ _

/-- At stage `j < n + C.size`, the ideal PRF experiment on `reduction3Step` reproduces
`hybridGame3 ... (j + 1)`. -/
theorem eval_idealExperiment_reduction3Step [Fintype K] [Nonempty K] [AddCommGroup K]
    [Fintype T] [DecidableEq T]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (htw : Function.Injective tw) (x : Fin n → Bool)
    (D : View3 C.topology K → ProbComp Bool) (j : ℕ) :
    ProbComp.eval (PRF.idealExperiment (reduction3Step C I F tw x D j)) =
      ProbComp.eval (hybridGame3 C I F tw x D (j + 1)) := by
  have hi : ProbComp.eval (PRF.idealExperiment (reduction3Step C I F tw x D j)) =
      (PMF.uniformOfFintype (HybCoins C K × (T → K × Bool))).bind fun p =>
        let coins := p.fst
        let f := p.snd
        let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
        let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
          decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
        let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
          let ⟨⟨g, _⟩, a⟩ := s
          if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
          else if target s then some (f (tw s))
          else none
        let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
          if target s then some (f (tw s)) else none
        let hw := hybWire C I F tw x coins slot00
        ProbComp.eval (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j))) := by
    simp only [PRF.idealExperiment, reduction3Step, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform, pure_bind, run_querySlots]
    rw [PMF.bind_comm]
    refine Eq.trans ?_ (PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (HybCoins C K × (T → K × Bool))) fun p =>
        let coins := p.fst
        let f := p.snd
        let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
        let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
          decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
        let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
          let ⟨⟨g, _⟩, a⟩ := s
          if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
          else if target s then some (f (tw s))
          else none
        let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
          if target s then some (f (tw s)) else none
        let hw := hybWire C I F tw x coins slot00
        ProbComp.eval (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j))))
    congr 1; funext coins; congr 1; funext f
    have hite : ∀ (b : Bool) (u v : K × Bool),
        (if b = true then some (if b = true then u else v) else none) =
          if b = true then some u else none := fun b _ _ => by cases b <;> rfl
    simp only [hite]
    rfl
  have hhyb : ProbComp.eval (hybridGame3 C I F tw x D (j + 1)) =
      (PMF.uniformOfFintype (HybCoins C K × (T → K × Bool))).bind fun p =>
        ProbComp.eval (D (hybView3 C I F tw x (j + 1) p.fst)) := by
    simp only [hybridGame3, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hconst :
        ((PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          ProbComp.eval (D (hybView3 C I F tw x (j + 1) coins))) =
        (PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          (PMF.uniformOfFintype (T → K × Bool)).bind fun _ =>
            ProbComp.eval (D (hybView3 C I F tw x (j + 1) coins)) := by
      congr 1; funext coins; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (HybCoins C K × (T → K × Bool))) fun p =>
        ProbComp.eval (D (hybView3 C I F tw x (j + 1) p.fst))
  let e1 := idealShiftFillerRowsEquiv C I F tw htw x j
  let e2 := idealSwapZeroSlotsEquiv C I F tw htw x j
  rw [hi, hhyb]
  rw [← PMF.uniformOfFintype_bind_equiv e1 fun p =>
    let coins := p.fst
    let f := p.snd
    let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
    let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
      decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
    let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
      let ⟨⟨g, _⟩, a⟩ := s
      if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
      else if target s then some (f (tw s))
      else none
    let slotOver : Slot C.topology → Option (K × Bool) := fun s =>
      if target s then some (f (tw s)) else none
    let hw := hybWire C I F tw x coins slot00
    ProbComp.eval (D (hybView3Of C I F tw x coins hw slotOver (isHiddenAt C hwPre j)))]
  rw [← PMF.uniformOfFintype_bind_equiv e2 fun p =>
    ProbComp.eval (D (hybView3 C I F tw x (j + 1) p.fst))]
  congr 1
  funext ⟨coins, f⟩
  refine congrArg (fun v => ProbComp.eval (D v)) ?_
  let coins1 := (idealShiftFn C I F tw x j (coins, f)).fst
  let f1 := (idealShiftFn C I F tw x j (coins, f)).snd
  let coins2 := (idealSwapZeroSlotsFn C I F tw x j (coins, f)).fst
  let hwPre := hybWire C I F tw x coins (hybSlot00Over C coins j)
  let target : Slot C.topology → Bool := fun ⟨⟨g, ρ⟩, a⟩ =>
    decide ((C.topology.wires g a).toNat = j ∧ ρ a ≠ (hwPre (C.topology.wires g a)).actCol)
  let slot00 : Slot C.topology → Option (K × Bool) := fun s =>
    let ⟨⟨g, _⟩, a⟩ := s
    if (C.topology.wires g a).toNat < j then some (coins.zeroSlot s)
    else if target s then some (f (tw s))
    else none
  let hw := hybWire C I F tw x coins slot00
  let hw1 := hybWire C I F tw x coins1 fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    if (C.topology.wires g a).toNat < j then some (coins1.zeroSlot s)
    else if decide ((C.topology.wires g a).toNat = j ∧
        ρ a ≠ (hybWire C I F tw x coins1 (hybSlot00Over C coins1 j)
          (C.topology.wires g a)).actCol) then some (f1 (tw s))
    else none
  let hw2 := hybWire C I F tw x coins2 (hybSlot00Over C coins2 (j + 1))
  change hybView3Of C I F tw x coins1 hw1
      (fun s =>
        if decide ((C.topology.wires s.fst.fst s.snd).toNat = j ∧
            s.fst.snd s.snd ≠ (hybWire C I F tw x coins1 (hybSlot00Over C coins1 j)
              (C.topology.wires s.fst.fst s.snd)).actCol) = true then
          some (f1 (tw s))
        else none)
      (isHiddenAt C (hybWire C I F tw x coins1 (hybSlot00Over C coins1 j)) j) =
    hybView3Of C I F tw x coins2 hw2 (fun _ => none) (isHiddenAt C hw2 (j + 1))
  have hwPre_c1 : hybWire C I F tw x coins1 (hybSlot00Over C coins1 j) = hwPre :=
    hybWire_congr_00 C I F tw x coins1 coins _ _ ⟨rfl, rfl, rfl⟩ rfl fun _ _ => rfl
  have hf1_non00 : ∀ g a, f1 (tw ⟨⟨g, fun _ => false⟩, a⟩) = f (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
    intro g a
    dsimp only [f1, idealShiftFn]
    by_cases hex : ∃ r a₀, rowWitness C I F tw x j coins r = some a₀ ∧
        tw ⟨r.toRow, a₀⟩ = tw ⟨⟨g, fun _ => false⟩, a⟩
    · exfalso
      have hslot := htw hex.choose_spec.choose_spec.right
      have hrow : hex.choose.toRow = ⟨g, fun _ => false⟩ := congrArg Sigma.fst hslot
      exact absurd hrow (NonZeroRow.toRow_ne_zero _ _)
    · exact dite_eq_right hex
  have hhw1_eq : hw1 = hw := by
    refine hybWire_congr_00 C I F tw x coins1 coins _ _ ⟨rfl, rfl, rfl⟩ rfl ?_
    intro g a
    rw [hwPre_c1]
    by_cases hlt : (C.topology.wires g a).toNat < j
    · simp [slot00, hlt, coins1, idealShiftFn]
    · by_cases htgt : (C.topology.wires g a).toNat = j ∧
          (hwPre (C.topology.wires g a)).actCol = true
      · simp [slot00, htgt.left, htgt.right, target, hf1_non00 g a]
      · simp [slot00, hlt, htgt, target]
  have hw_le_pre : ∀ w, w.toNat ≤ j → hw w = hwPre w := by
    intro w hle
    suffices h : ∀ fuel w, wireFuel w ≤ fuel → w.toNat ≤ j → hw w = hwPre w from
      h (wireFuel w) w le_rfl hle
    intro fuel
    induction fuel with
    | zero =>
      intro w hwf _; cases w with
      | input i => rfl
      | gate g => simp [wireFuel] at hwf
    | succ fuel ih =>
      intro w hwf hle
      cases w with
      | input i => rfl
      | gate g =>
        have hin : ∀ a, hw (C.topology.wires g a) = hwPre (C.topology.wires g a) := fun a =>
          ih _ (by have := wireFuel_input_lt C g a; simp only [wireFuel] at hwf; omega)
            (le_of_lt (lt_of_lt_of_le (C.isOrdered_topology g a) hle))
        dsimp only [hw, hwPre]
        rw [hybWire_gate, hybWire_gate]
        dsimp only
        have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
              F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
            ∑ a, if !(hwPre (C.topology.wires g a)).actCol then
              F (hwPre (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins j ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hwPre (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hin a]
          have hlt_a : (C.topology.wires g a).toNat < j :=
            lt_of_lt_of_le (C.isOrdered_topology g a) hle
          simp [slot00, hybSlot00Over, hlt_a]
        have hb : (I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol) =
            I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) +
                (hwPre (C.topology.wires g a)).actCol := by
          congr 1; funext a; rw [hin a]
        rw [hmask, hb]
  have hhw2_eq : hw2 = hw := by
    funext w
    suffices h : ∀ fuel w, wireFuel w ≤ fuel → hw2 w = hw w from h (wireFuel w) w le_rfl
    intro fuel
    induction fuel with
    | zero =>
      intro w hwf
      cases w with
      | input i =>
        dsimp only [hw2, hw]
        simp only [hybWire_input, coins2, idealSwapZeroSlotsFn]
      | gate g => simp [wireFuel] at hwf
    | succ fuel ih =>
      intro w hwf
      cases w with
      | input i =>
        dsimp only [hw2, hw]
        simp only [hybWire_input, coins2, idealSwapZeroSlotsFn]
      | gate g =>
        have hin : ∀ a, hw2 (C.topology.wires g a) = hw (C.topology.wires g a) := by
          intro a
          have hltf : wireFuel (C.topology.wires g a) ≤ fuel := by
            have := wireFuel_input_lt C g a
            simp only [wireFuel] at hwf
            omega
          exact ih _ hltf
        dsimp only [hw2, hw]
        rw [hybWire_gate, hybWire_gate]
        dsimp only
        have hmask : (∑ a, if !(hw2 (C.topology.wires g a)).actCol then
              F (hw2 (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match hybSlot00Over C coins2 (j + 1) ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw2 (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
            ∑ a, if !(hw (C.topology.wires g a)).actCol then
              F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else match slot00 ⟨⟨g, fun _ => false⟩, a⟩ with
              | some v => v
              | none => F (hw (C.topology.wires g a)).inactiveKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hin a]
          cases hact : (hw (C.topology.wires g a)).actCol
          · rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hybSlot00Over, slot00]
            by_cases hlt : (C.topology.wires g a).toNat < j
            · have hlt1 : (C.topology.wires g a).toNat < j + 1 := by omega
              have hne : (C.topology.wires g a).toNat ≠ j := ne_of_lt hlt
              simp [hlt, hlt1, coins2, idealSwapZeroSlotsFn, hne]
            · by_cases heq : (C.topology.wires g a).toNat = j
              · have hlt1 : (C.topology.wires g a).toNat < j + 1 := by omega
                have hact_pre : (hwPre (C.topology.wires g a)).actCol = true := by
                  rw [← hw_le_pre _ (le_of_eq heq), hact]
                have h_act_unfold : (hybWire C I F tw x coins (hybSlot00Over C coins j)
                    (C.topology.wires g a)).actCol = true := hact_pre
                rw [ite_eq_left hlt1, ite_eq_right hlt]
                simp only [coins2, idealSwapZeroSlotsFn, target, heq, hact_pre, h_act_unfold,
                  Bool.false_eq_true, ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte]
              · have hnotlt1 : ¬ (C.topology.wires g a).toNat < j + 1 := by omega
                simp [hlt, hnotlt1, heq, target]
        have hb : (I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) + (hw2 (C.topology.wires g a)).actCol) =
            I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol := by
          congr 1; funext a; rw [hin a]
        have hhw_def : hybWire C I F tw x coins slot00 = hw := rfl
        have hgk : coins2.gateKey g = coins.gateKey g := rfl
        rw [hmask, hb, hhw_def, hgk]
  apply View3.ext
  · funext r
    rw [hwPre_c1, hhw1_eq, hhw2_eq]
    by_cases hhid0 : isHiddenAt C hwPre j r = true
    · have hhid1 : isHiddenAt C hw (j + 1) r = true := by
        simp only [isHiddenAt, decide_eq_true_eq] at hhid0 ⊢
        rcases hhid0 with ⟨a, ha1, ha2⟩
        exact ⟨a, by rw [hw_le_pre _ (le_of_lt ha2)]; exact ha1, by omega⟩
      have hfiller : coins1.filler r = coins2.filler r := by
        have hwit : rowWitness C I F tw x j coins r = none := by
          dsimp only [rowWitness]
          exact dite_eq_right (fun ⟨h, _⟩ => Bool.false_ne_true (h.symm.trans hhid0))
        simp [coins1, coins2, idealShiftFn, idealSwapZeroSlotsFn, hwit]
      exact (hybView3Of_table_hidden C I F tw x coins1 hw _ _ r hhid0).trans
        (hfiller.trans (hybView3Of_table_hidden C I F tw x coins2 hw _ _ r hhid1).symm)
    · have hhid0_false : isHiddenAt C hwPre j r = false :=
        Bool.eq_false_iff.mpr hhid0
      by_cases hhid1 : isHiddenAt C hwPre (j + 1) r = true
      · have hwit_ex : ∃ a₀, rowWitness C I F tw x j coins r = some a₀ ∧
            r.colours a₀ ≠ (hwPre (C.topology.wires r.gate a₀)).actCol ∧
            (C.topology.wires r.gate a₀).toNat = j := by
          have hcond : isHiddenAt C hwPre j r = false ∧ isHiddenAt C hwPre (j + 1) r = true :=
            ⟨hhid0_false, hhid1⟩
          have hEx : ∃ a, r.colours a ≠ (hwPre (C.topology.wires r.gate a)).actCol ∧
              (C.topology.wires r.gate a).toNat = j := by
            have h1 : ∃ a, r.colours a ≠ (hwPre (C.topology.wires r.gate a)).actCol ∧
                (C.topology.wires r.gate a).toNat < j + 1 := by
              simpa only [isHiddenAt, decide_eq_true_eq] using hhid1
            rcases h1 with ⟨a, ha1, ha2⟩
            have hnotlt : ¬ (C.topology.wires r.gate a).toNat < j := fun hlt => by
              have : isHiddenAt C hwPre j r = true := by
                simp only [isHiddenAt, decide_eq_true_eq]
                exact ⟨a, ha1, hlt⟩
              rw [hhid0_false] at this
              exact Bool.false_ne_true this
            exact ⟨a, ha1, by omega⟩
          refine ⟨Classical.choose hEx, ?_, Classical.choose_spec hEx⟩
          dsimp only [rowWitness]
          exact dite_eq_left hcond
        rcases hwit_ex with ⟨a₀, ha₀, ha₀_spec⟩
        have htgt_a₀ : decide ((C.topology.wires r.gate a₀).toNat = j ∧
            r.colours a₀ ≠ (hwPre (C.topology.wires r.gate a₀)).actCol) = true := by
          simp [ha₀_spec.left, ha₀_spec.right]
        have hcoins2_filler : coins2.filler r = coins.filler r := rfl
        have hf1_a₀ : f1 (tw ⟨r.toRow, a₀⟩) =
            fillerShiftSub C I F tw x j coins f r a₀ := by
          have hex : ∃ r' a₀', rowWitness C I F tw x j coins r' = some a₀' ∧
              tw ⟨r'.toRow, a₀'⟩ = tw ⟨r.toRow, a₀⟩ := ⟨r, a₀, ha₀, rfl⟩
          dsimp only [f1, idealShiftFn]
          rw [dite_eq_left hex]
          have hslot : (⟨hex.choose.toRow, hex.choose_spec.choose⟩ : Slot C.topology) =
              ⟨r.toRow, a₀⟩ := htw hex.choose_spec.choose_spec.right
          have hr_eq : hex.choose = r :=
            NonZeroRow.toRow_injective (congrArg Sigma.fst hslot)
          have ha₀_heq : HEq hex.choose_spec.choose a₀ :=
            rowWitness_snd_eq C I F tw x j coins hr_eq hex.choose_spec.choose_spec.left ha₀
          exact fillerShiftSub_congr C I F tw x j coins f hr_eq ha₀_heq
        have hhid2 : isHiddenAt C hw (j + 1) r = true := by
          simp only [isHiddenAt, decide_eq_true_eq]
          exact ⟨a₀, by rw [hw_le_pre _ (le_of_eq ha₀_spec.right)]; exact ha₀_spec.left, by omega⟩
        have hf1_rest : ∀ a ∈ Finset.univ.erase a₀,
            target ⟨r.toRow, a⟩ = true → f1 (tw ⟨r.toRow, a⟩) = f (tw ⟨r.toRow, a⟩) := by
          intro a ha _
          have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).left
          dsimp only [f1, idealShiftFn]
          by_cases hex : ∃ r' a₀', rowWitness C I F tw x j coins r' = some a₀' ∧
              tw ⟨r'.toRow, a₀'⟩ = tw ⟨r.toRow, a⟩
          · exfalso
            have hslot : (⟨hex.choose.toRow, hex.choose_spec.choose⟩ : Slot C.topology) =
                ⟨r.toRow, a⟩ := htw hex.choose_spec.choose_spec.right
            have hr_eq : hex.choose = r :=
              NonZeroRow.toRow_injective (congrArg Sigma.fst hslot)
            have ha₀_heq : HEq hex.choose_spec.choose a₀ :=
              rowWitness_snd_eq C I F tw x j coins hr_eq hex.choose_spec.choose_spec.left ha₀
            have hfin_heq : HEq hex.choose_spec.choose a := slot_snd_eq C hr_eq hslot
            exact hane (eq_of_heq (hfin_heq.symm.trans ha₀_heq))
          · exact dite_eq_right hex
        have hmask :
            (∑ a : Fin (C.topology.arity r.gate),
              match (if decide ((C.topology.wires r.toRow.fst a).toNat = j ∧
                    r.toRow.snd a ≠ (hwPre (C.topology.wires r.toRow.fst a)).actCol) = true then
                  some (f1 (tw ⟨r.toRow, a⟩)) else none) with
                | some v => v
                | none => F (if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
                    (hw (C.topology.wires r.gate a)).activeKey
                  else (hw (C.topology.wires r.gate a)).inactiveKey) (tw ⟨r.toRow, a⟩)) =
            fillerShiftSub C I F tw x j coins f r a₀ +
              ∑ a ∈ Finset.univ.erase a₀,
                if target ⟨r.toRow, a⟩ then f (tw ⟨r.toRow, a⟩)
                else F (if r.colours a = (hw (C.topology.wires r.gate a)).actCol then
                    (hw (C.topology.wires r.gate a)).activeKey
                  else (hw (C.topology.wires r.gate a)).inactiveKey)
                  (tw ⟨r.toRow, a⟩) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
          have htgt_true : decide ((C.topology.wires r.toRow.fst a₀).toNat = j ∧
              r.toRow.snd a₀ ≠ (hwPre (C.topology.wires r.toRow.fst a₀)).actCol) = true := htgt_a₀
          rw [ite_eq_left htgt_true]
          change f1 (tw ⟨r.toRow, a₀⟩) + _ = fillerShiftSub C I F tw x j coins f r a₀ + _
          rw [hf1_a₀]
          refine congrArg (_ + ·) (Finset.sum_congr rfl fun a ha => ?_)
          by_cases ht : target ⟨r.toRow, a⟩ = true
          · have ht' : decide ((C.topology.wires r.toRow.fst a).toNat = j ∧
                r.toRow.snd a ≠ (hwPre (C.topology.wires r.toRow.fst a)).actCol) = true := ht
            rw [ite_eq_left ht', ite_eq_left ht]
            exact hf1_rest a ha ht
          · have ht' : ¬ decide ((C.topology.wires r.toRow.fst a).toNat = j ∧
                r.toRow.snd a ≠ (hwPre (C.topology.wires r.toRow.fst a)).actCol) = true := ht
            rw [ite_eq_right ht', ite_eq_right ht]
        exact hybView3Of_table_shift C I F tw x coins1 coins2 coins f j r a₀
          _ _ _ _ hhid0_false hhid2 hcoins2_filler hmask
      · have hhid2_false : isHiddenAt C hw (j + 1) r = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          apply hhid1
          simp only [isHiddenAt, decide_eq_true_eq] at h ⊢
          rcases h with ⟨a, ha1, ha2⟩
          exact ⟨a, by rw [← hw_le_pre _ (Nat.lt_succ_iff.mp ha2)]; exact ha1, ha2⟩
        refine hybView3Of_table_eq C I F tw x coins1 coins2 hw _ _ _ _ r
          hhid0_false hhid2_false fun a => ?_
        have htgt_false : ¬ decide ((C.topology.wires r.toRow.fst a).toNat = j ∧
            r.toRow.snd a ≠ (hwPre (C.topology.wires r.toRow.fst a)).actCol) = true := by
          intro h
          rw [decide_eq_true_eq] at h
          exact hhid1 (by
            simp only [isHiddenAt, decide_eq_true_eq]
            exact ⟨a, h.right, Nat.lt_succ_iff.mpr h.left.le⟩)
        rw [ite_eq_right htgt_false]
  · funext outIdx
    change C.program.trace I x (C.outputs outIdx) + (hw1 (C.outputs outIdx)).actCol +
        coins1.decCoin outIdx =
      C.program.trace I x (C.outputs outIdx) + (hw2 (C.outputs outIdx)).actCol +
        coins2.decCoin outIdx
    rw [hhw1_eq, hhw2_eq]
    rfl
  · funext i
    change (coins1.actKeyIn i, coins1.actIn i) = (coins2.actKeyIn i, coins2.actIn i)
    rfl
  · change coins1.decCoin = coins2.decCoin
    rfl

/-! ### Stage `n + C.size` equals `simGame3` and full PRF hybrid theorem -/

private theorem simActive_gate_eq_aux [AddCommGroup K] (C : Circuit σ n m)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (actRand : Wire n C.size → K × Bool)
    (g : Fin C.size) :
    simActive C.topology F tw actRand (.gate g) =
      let inLab := fun a => simActive C.topology F tw actRand (C.topology.wires g a)
      if _h : ∃ a, (inLab a).snd = true then actRand (.gate g)
      else
        let m := ∑ a, F (inLab a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩)
        (-m.fst, m.snd) := by
  rw [simActive_gate]
  dsimp only
  by_cases h : ∃ a, (simActive C.topology F tw actRand (C.topology.wires g a)).snd = true
  · have hne : (fun a => (simActive C.topology F tw actRand (C.topology.wires g a)).snd) ≠
        fun _ => false := by
      intro heq
      rcases h with ⟨a, ha⟩
      have := congrFun heq a
      rw [ha] at this
      exact Bool.false_ne_true.symm this
    simp [h, hne]
  · have heq : (fun a => (simActive C.topology F tw actRand (C.topology.wires g a)).snd) =
        fun _ => false := by
      funext a
      exact Bool.eq_false_iff.mpr fun ht => h ⟨a, ht⟩
    simp [h, heq]

private noncomputable def simCoinsToFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (p : HybCoins C K × (Fin C.size → K × Bool)) :
    ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
      ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool)) :=
  let coins := p.fst
  let unusedSimGate := p.snd
  let hw := hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
  let actRand : Wire n C.size → K × Bool
    | .input i => (coins.actKeyIn i, coins.actIn i)
    | .gate g =>
      let inLab := fun a => ((hw (C.topology.wires g a)).activeKey,
        (hw (C.topology.wires g a)).actCol)
      if _h : ∃ a, (inLab a).snd = true then
        ((hw (.gate g)).activeKey, (hw (.gate g)).actCol)
      else unusedSimGate g
  let unusedK : Fin C.size → K := fun g =>
    let inLab := fun a => ((hw (C.topology.wires g a)).activeKey,
      (hw (C.topology.wires g a)).actCol)
    if _h : ∃ a, (inLab a).snd = true then (hw (.gate g)).inactiveKey
    else coins.gateKey g
  let unusedSlot : Slot C.topology → K × Bool := fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    if ρ = fun _ => false then
      let inLab := fun a' => ((hw (C.topology.wires g a')).activeKey,
        (hw (C.topology.wires g a')).actCol)
      if h : ∃ a', (inLab a').snd = true then
        if a = Classical.choose h then unusedSimGate g else coins.zeroSlot s
      else coins.zeroSlot s
    else coins.zeroSlot s
  ((actRand, coins.filler, coins.decCoin), (coins.inactKeyIn, unusedK, unusedSlot))

private noncomputable def simCoinsInvFn [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool)
    (q : ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
      ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool))) :
    HybCoins C K × (Fin C.size → K × Bool) :=
  let ⟨⟨actRand, filler, decCoin⟩, ⟨inactKeyIn, unusedK, unusedSlot⟩⟩ := q
  let inLab (g : Fin C.size) (a : Fin (C.topology.arity g)) : K × Bool :=
    simActive C.topology F tw actRand (C.topology.wires g a)
  let gateKey : Fin C.size → K := fun g =>
    if _h : ∃ a, (inLab g a).snd = true then
      let b00 := I (C.program.lines g).op fun a =>
        C.program.trace I x (C.topology.wires g a) + (inLab g a).snd
      if b00 = C.program.trace I x (.gate g) then unusedK g else (actRand (.gate g)).fst
    else unusedK g
  let zeroSlot : Slot C.topology → K × Bool := fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    if ρ = fun _ => false then
      if h : ∃ a', (inLab g a').snd = true then
        let a₀ := Classical.choose h
        if a = a₀ then
          let rest := ∑ a' ∈ Finset.univ.erase a₀,
            if !(inLab g a').snd then F (inLab g a').fst (tw ⟨⟨g, fun _ => false⟩, a'⟩)
            else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩
          let b00 := I (C.program.lines g).op fun a' =>
            C.program.trace I x (C.topology.wires g a') + (inLab g a').snd
          let z2 := C.program.trace I x (.gate g) + rest.snd + b00 + (actRand (.gate g)).snd
          let z1 :=
            if b00 = C.program.trace I x (.gate g) then -(actRand (.gate g)).fst - rest.fst
            else -unusedK g - rest.fst
          (z1, z2)
        else unusedSlot s
      else unusedSlot s
    else unusedSlot s
  let unusedSimGate : Fin C.size → K × Bool := fun g =>
    if h : ∃ a, (inLab g a).snd = true then unusedSlot ⟨⟨g, fun _ => false⟩, Classical.choose h⟩
    else actRand (.gate g)
  (⟨fun i => (actRand (.input i)).snd, fun i => (actRand (.input i)).fst, gateKey,
    inactKeyIn, filler, zeroSlot, decCoin⟩, unusedSimGate)

private theorem simCoinsToFn_left_inv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (p : HybCoins C K × (Fin C.size → K × Bool)) :
    simCoinsInvFn C I F tw x (simCoinsToFn C I F tw x p) = p := by
  rcases p with ⟨coins, unusedSimGate⟩
  dsimp only [simCoinsToFn, simCoinsInvFn]
  let hw := hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
  let actRand : Wire n C.size → K × Bool
    | .input i => (coins.actKeyIn i, coins.actIn i)
    | .gate g =>
      let inLab := fun a => ((hw (C.topology.wires g a)).activeKey,
        (hw (C.topology.wires g a)).actCol)
      if _h : ∃ a, (inLab a).snd = true then
        ((hw (.gate g)).activeKey, (hw (.gate g)).actCol)
      else unusedSimGate g
  let unusedK : Fin C.size → K := fun g =>
    let inLab := fun a => ((hw (C.topology.wires g a)).activeKey,
      (hw (C.topology.wires g a)).actCol)
    if _h : ∃ a, (inLab a).snd = true then (hw (.gate g)).inactiveKey
    else coins.gateKey g
  let unusedSlot : Slot C.topology → K × Bool := fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    if ρ = fun _ => false then
      let inLab := fun a' => ((hw (C.topology.wires g a')).activeKey,
        (hw (C.topology.wires g a')).actCol)
      if h : ∃ a', (inLab a').snd = true then
        if a = Classical.choose h then unusedSimGate g else coins.zeroSlot s
      else coins.zeroSlot s
    else coins.zeroSlot s
  have hagree : ∀ w, simActive C.topology F tw actRand w = ((hw w).activeKey, (hw w).actCol) := by
        intro w
        suffices h : ∀ fuel w, wireFuel w ≤ fuel →
            simActive C.topology F tw actRand w = ((hw w).activeKey, (hw w).actCol) from
          h (wireFuel w) w le_rfl
        intro fuel
        induction fuel with
        | zero =>
          intro w hwf; cases w with
          | input i => rfl
          | gate g => simp [wireFuel] at hwf
        | succ fuel ih =>
          intro w hwf; cases w with
          | input i => rfl
          | gate g =>
            have hin : ∀ a, simActive C.topology F tw actRand (C.topology.wires g a) =
                ((hw (C.topology.wires g a)).activeKey, (hw (C.topology.wires g a)).actCol) := by
              intro a
              exact ih _ (by have := wireFuel_input_lt C g a; simp only [wireFuel] at hwf; omega)
            rw [simActive_gate_eq_aux]
            dsimp only
            have hin_eq : ∀ a, simActive C.topology F tw actRand (C.topology.wires g a) =
                ((hw (C.topology.wires g a)).activeKey,
                  (hw (C.topology.wires g a)).actCol) := hin
            simp only [hin_eq]
            split_ifs with hEx
            · simp [actRand, hEx]
            · have hall_false : ∀ a, (hw (C.topology.wires g a)).actCol = false := fun a =>
                Bool.eq_false_iff.mpr fun ht => hEx ⟨a, ht⟩
              have hmask : (∑ a, F (hw (C.topology.wires g a)).activeKey
                    (tw ⟨⟨g, fun _ => false⟩, a⟩)) =
                  ∑ a, if !(hw (C.topology.wires g a)).actCol then
                    F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
                  else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩ :=
                Finset.sum_congr rfl fun a _ => by simp [hall_false a]
              have hb00 : (I (C.program.lines g).op fun a =>
                    C.program.trace I x (C.topology.wires g a) +
                      (hw (C.topology.wires g a)).actCol) =
                  C.program.trace I x (.gate g) := by
                have harg : (I (C.program.lines g).op fun a =>
                    C.program.trace I x (C.topology.wires g a) +
                      (hw (C.topology.wires g a)).actCol) =
                    I (C.program.lines g).op fun a =>
                      C.program.trace I x ((C.program.lines g).wires a) := by
                  congr 1; funext a; rw [hall_false a, bool_add_false]; rfl
                exact harg.trans (Program.lines_eval C.program I x g)
              have hhw_g : hw (.gate g) =
                  { actCol := (∑ a, F (hw (C.topology.wires g a)).activeKey
                        (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd
                    activeKey := -(∑ a, F (hw (C.topology.wires g a)).activeKey
                        (tw ⟨⟨g, fun _ => false⟩, a⟩)).fst
                    inactiveKey := coins.gateKey g } := by
                dsimp only [hw]
                rw [hybWire_gate]
                dsimp only
                set m := ∑ a, if !(hw (C.topology.wires g a)).actCol then
                    F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
                  else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
                set b := I (C.program.lines g).op fun a =>
                  C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol
                have hm : m = ∑ a, F (hw (C.topology.wires g a)).activeKey
                    (tw ⟨⟨g, fun _ => false⟩, a⟩) := hmask.symm
                have hb : b = C.program.trace I x (.gate g) := hb00
                rw [hm, hb]
                simp only [↓reduceIte]
                ext
                · cases C.program.trace I x (.gate g) <;>
                    cases (∑ a, F (hw (C.topology.wires g a)).activeKey
                      (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd <;> rfl
                · rfl
                · rfl
              rw [hhw_g]
  have hagree_col : ∀ w, (simActive C.topology F tw actRand w).snd = (hw w).actCol :=
    fun w => congrArg Prod.snd (hagree w)
  have hagree_key : ∀ w, (simActive C.topology F tw actRand w).fst = (hw w).activeKey :=
    fun w => congrArg Prod.fst (hagree w)
  have hgate : (fun g =>
        if _h : ∃ a, (simActive C.topology F tw actRand (C.topology.wires g a)).snd = true then
          let b00 := I (C.program.lines g).op fun a =>
            C.program.trace I x (C.topology.wires g a) +
              (simActive C.topology F tw actRand (C.topology.wires g a)).snd
          if b00 = C.program.trace I x (.gate g) then unusedK g else (actRand (.gate g)).fst
        else unusedK g) = coins.gateKey := by
    funext g
    simp only [hagree_col]
    by_cases hEx : ∃ a, (hw (C.topology.wires g a)).actCol = true
    · have hact : actRand (.gate g) =
          ((hw (.gate g)).activeKey, (hw (.gate g)).actCol) := by
        dsimp only [actRand]
        exact dite_eq_left hEx
      have hun_k : unusedK g = (hw (.gate g)).inactiveKey := by
        dsimp only [unusedK]
        exact dite_eq_left hEx
      rw [dite_eq_left hEx, hact, hun_k]
      change (if (I (C.program.lines g).op fun a => C.program.trace I x (C.topology.wires g a) +
            (hw (C.topology.wires g a)).actCol) = C.program.trace I x (.gate g) then
          (hybWire C I F tw x coins (fun s => some (coins.zeroSlot s)) (.gate g)).inactiveKey
        else (hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
          (.gate g)).activeKey) = coins.gateKey g
      rw [hybWire_gate]
      dsimp only
      split_ifs <;> rfl
    · have hun_k : unusedK g = coins.gateKey g := by
        dsimp only [unusedK]
        exact dite_eq_right hEx
      rw [dite_eq_right hEx, hun_k]
  have hzero : (fun s =>
        let ⟨⟨g, ρ⟩, a⟩ := s
        if ρ = fun _ => false then
          if h : ∃ a', (simActive C.topology F tw actRand (C.topology.wires g a')).snd = true then
            let a₀ := Classical.choose h
            if a = a₀ then
              let rest := ∑ a' ∈ Finset.univ.erase a₀,
                if !(simActive C.topology F tw actRand (C.topology.wires g a')).snd then
                  F (simActive C.topology F tw actRand (C.topology.wires g a')).fst
                    (tw ⟨⟨g, fun _ => false⟩, a'⟩)
                else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩
              let b00 := I (C.program.lines g).op fun a' =>
                C.program.trace I x (C.topology.wires g a') +
                  (simActive C.topology F tw actRand (C.topology.wires g a')).snd
              let z2 := C.program.trace I x (.gate g) + rest.snd + b00 + (actRand (.gate g)).snd
              let z1 :=
                if b00 = C.program.trace I x (.gate g) then -(actRand (.gate g)).fst - rest.fst
                else -unusedK g - rest.fst
              (z1, z2)
            else unusedSlot s
          else unusedSlot s
        else unusedSlot s) = coins.zeroSlot := by
    funext ⟨⟨g, ρ⟩, a⟩
    by_cases hρ : ρ = fun _ => false
    · subst hρ
      simp only [↓reduceIte, hagree_col, hagree_key]
      by_cases hEx : ∃ a', (hw (C.topology.wires g a')).actCol = true
      · let a₀ := Classical.choose hEx
        have ha₀_true : (hw (C.topology.wires g a₀)).actCol = true := Classical.choose_spec hEx
        by_cases ha : a = a₀
        · subst ha
          have hact_gate : actRand (.gate g) =
              ((hw (.gate g)).activeKey, (hw (.gate g)).actCol) := by
            dsimp only [actRand]
            exact dite_eq_left hEx
          have hun_k : unusedK g = (hw (.gate g)).inactiveKey := by
            dsimp only [unusedK]
            exact dite_eq_left hEx
          rw [dite_eq_left hEx, ite_eq_left rfl, hact_gate, hun_k]
          let rest := ∑ a' ∈ Finset.univ.erase (Classical.choose hEx),
            if !(hw (C.topology.wires g a')).actCol then
              F (hw (C.topology.wires g a')).activeKey (tw ⟨⟨g, fun _ => false⟩, a'⟩)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a'⟩
          have hrest_eq : (∑ a' ∈ Finset.univ.erase (Classical.choose hEx),
                if !(hw (C.topology.wires g a')).actCol then
                  F (hw (C.topology.wires g a')).activeKey (tw ⟨⟨g, fun _ => false⟩, a'⟩)
                else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩) = rest := by
            dsimp only [rest]
            refine Finset.sum_congr rfl fun a' ha' => ?_
            have hane : a' ≠ Classical.choose hEx := (Finset.mem_erase.mp ha').left
            dsimp only [unusedSlot]
            simp [hEx, hane]
          rw [hrest_eq]
          have hhw_g : hw (.gate g) =
              let mask00 := coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest
              let b00 := I (C.program.lines g).op fun a' =>
                C.program.trace I x (C.topology.wires g a') + (hw (C.topology.wires g a')).actCol
              let actColOut := C.program.trace I x (.gate g) + (mask00.snd + b00)
              if b00 = C.program.trace I x (.gate g) then ⟨actColOut, -mask00.fst, coins.gateKey g⟩
              else ⟨actColOut, coins.gateKey g, -mask00.fst⟩ := by
            dsimp only [hw]
            rw [hybWire_gate]
            dsimp only
            have hmask_split : (∑ a', if !(hw (C.topology.wires g a')).actCol then
                  F (hw (C.topology.wires g a')).activeKey (tw ⟨⟨g, fun _ => false⟩, a'⟩)
                else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a'⟩) =
                coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
              have ha₀_term :
                  (if !(hw (C.topology.wires g a₀)).actCol then
                    F (hw (C.topology.wires g a₀)).activeKey (tw ⟨⟨g, fun _ => false⟩, a₀⟩)
                  else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩) =
                  coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ := by
                simp only [ha₀_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rw [ha₀_term]
            rw [hmask_split]
          rw [hhw_g]
          dsimp only
          split_ifs
          · ext
            · simp only [Prod.fst_add]; abel
            · simp only [Prod.snd_add]
              set bVal := I (C.program.lines g).op fun a' =>
                C.program.trace I x (C.topology.wires g a') + (hw (C.topology.wires g a')).actCol
              cases C.program.trace I x (.gate g) <;>
                cases (coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩).snd <;>
                cases rest.snd <;> cases bVal <;> decide
          · ext
            · simp only [Prod.fst_add]; abel
            · simp only [Prod.snd_add]
              set bVal := I (C.program.lines g).op fun a' =>
                C.program.trace I x (C.topology.wires g a') + (hw (C.topology.wires g a')).actCol
              cases C.program.trace I x (.gate g) <;>
                cases (coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩).snd <;>
                cases rest.snd <;> cases bVal <;> decide
        · have ha' : a ≠ Classical.choose hEx := ha
          rw [dite_eq_left hEx, ite_eq_right ha']
          dsimp only [unusedSlot]
          simp only [↓reduceIte, hEx, ↓reduceDIte, ite_eq_right ha']
      · rw [dite_eq_right hEx]
        dsimp only [unusedSlot]
        simp only [↓reduceIte, hEx, ↓reduceDIte]
    · change (if ρ = fun _ => false then _ else unusedSlot ⟨⟨g, ρ⟩, a⟩) =
        coins.zeroSlot ⟨⟨g, ρ⟩, a⟩
      rw [ite_eq_right hρ]
      dsimp only [unusedSlot]
      exact ite_eq_right hρ
  have hunused : (fun g =>
        if h : ∃ a, (simActive C.topology F tw actRand (C.topology.wires g a)).snd = true then
          unusedSlot ⟨⟨g, fun _ => false⟩, Classical.choose h⟩
        else actRand (.gate g)) = unusedSimGate := by
    funext g
    simp only [hagree_col]
    by_cases hEx : ∃ a, (hw (C.topology.wires g a)).actCol = true
    · rw [dite_eq_left hEx]
      dsimp only [unusedSlot]
      simp only [↓reduceIte, hEx, ↓reduceDIte]
    · have hact_neg : actRand (.gate g) = unusedSimGate g := by
        dsimp only [actRand]
        exact dite_eq_right hEx
      rw [dite_eq_right hEx, hact_neg]
  have hyb_ext : ∀ {c₁ c₂ : HybCoins C K},
      c₁.actIn = c₂.actIn → c₁.actKeyIn = c₂.actKeyIn →
      c₁.gateKey = c₂.gateKey → c₁.inactKeyIn = c₂.inactKeyIn →
      c₁.filler = c₂.filler → c₁.zeroSlot = c₂.zeroSlot →
      c₁.decCoin = c₂.decCoin → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 h3 h4 h5 h6 h7
    cases c₁; cases c₂; simp_all
  exact Prod.ext (hyb_ext rfl rfl hgate rfl rfl hzero rfl) hunused

private theorem simCoinsToFn_right_inv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool)
    (q : ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
      ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool))) :
    simCoinsToFn C I F tw x (simCoinsInvFn C I F tw x q) = q := by
  rcases q with ⟨⟨actRand, filler, decCoin⟩, ⟨inactKeyIn, unusedK, unusedSlot⟩⟩
  let inLab (g : Fin C.size) (a : Fin (C.topology.arity g)) : K × Bool :=
    simActive C.topology F tw actRand (C.topology.wires g a)
  let gateKey : Fin C.size → K := fun g =>
    if _h : ∃ a, (inLab g a).snd = true then
      let b00 := I (C.program.lines g).op fun a =>
        C.program.trace I x (C.topology.wires g a) + (inLab g a).snd
      if b00 = C.program.trace I x (.gate g) then unusedK g else (actRand (.gate g)).fst
    else unusedK g
  let zeroSlot : Slot C.topology → K × Bool := fun s =>
    let ⟨⟨g, ρ⟩, a⟩ := s
    if ρ = fun _ => false then
      if h : ∃ a', (inLab g a').snd = true then
        let a₀ := Classical.choose h
        if a = a₀ then
          let rest := ∑ a' ∈ Finset.univ.erase a₀,
            if !(inLab g a').snd then F (inLab g a').fst (tw ⟨⟨g, fun _ => false⟩, a'⟩)
            else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩
          let b00 := I (C.program.lines g).op fun a' =>
            C.program.trace I x (C.topology.wires g a') + (inLab g a').snd
          let z2 := C.program.trace I x (.gate g) + rest.snd + b00 + (actRand (.gate g)).snd
          let z1 :=
            if b00 = C.program.trace I x (.gate g) then -(actRand (.gate g)).fst - rest.fst
            else -unusedK g - rest.fst
          (z1, z2)
        else unusedSlot s
      else unusedSlot s
    else unusedSlot s
  let coins : HybCoins C K :=
    ⟨fun i => (actRand (.input i)).snd, fun i => (actRand (.input i)).fst, gateKey,
      inactKeyIn, filler, zeroSlot, decCoin⟩
  let hw := hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
  have hagree : ∀ w, ((hw w).activeKey, (hw w).actCol) = simActive C.topology F tw actRand w := by
    intro w
    suffices h : ∀ fuel w, wireFuel w ≤ fuel →
        ((hw w).activeKey, (hw w).actCol) = simActive C.topology F tw actRand w from
      h (wireFuel w) w le_rfl
    intro fuel
    induction fuel with
    | zero =>
      intro w hwf; cases w with
      | input i => rfl
      | gate g => simp [wireFuel] at hwf
    | succ fuel ih =>
      intro w hwf; cases w with
      | input i => rfl
      | gate g =>
        have hin : ∀ a, ((hw (C.topology.wires g a)).activeKey,
            (hw (C.topology.wires g a)).actCol) = inLab g a := by
          intro a
          exact ih _ (by have := wireFuel_input_lt C g a; simp only [wireFuel] at hwf; omega)
        have hin_col : ∀ a, (hw (C.topology.wires g a)).actCol = (inLab g a).snd :=
          fun a => congrArg Prod.snd (hin a)
        have hin_act : ∀ a, (hw (C.topology.wires g a)).activeKey = (inLab g a).fst :=
          fun a => congrArg Prod.fst (hin a)
        rw [simActive_gate_eq_aux]
        dsimp only
        have hhw_g : hw (.gate g) = hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
            (.gate g) := rfl
        rw [hhw_g, hybWire_gate]
        dsimp only
        by_cases hEx : ∃ a, (inLab g a).snd = true
        · let a₀ := Classical.choose hEx
          have ha₀_true : (inLab g a₀).snd = true := Classical.choose_spec hEx
          let rest := ∑ a' ∈ Finset.univ.erase a₀,
            if !(inLab g a').snd then F (inLab g a').fst (tw ⟨⟨g, fun _ => false⟩, a'⟩)
            else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩
          have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
                F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
              else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
              coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
            have ha₀_hw : (hw (C.topology.wires g a₀)).actCol = true := by
              rw [hin_col a₀]; exact ha₀_true
            simp only [ha₀_hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            dsimp only [rest]
            congr 1
            refine Finset.sum_congr rfl fun a ha => ?_
            have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).left
            rw [hin_col a, hin_act a]
            have hzero_a : coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩ =
                unusedSlot ⟨⟨g, fun _ => false⟩, a⟩ := by
              dsimp only [coins, zeroSlot]
              rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_right hane]
            simp only [hzero_a]
          have hb00_eq : (I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) +
                  (hw (C.topology.wires g a)).actCol) =
              I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) + (inLab g a).snd := by
            refine congrArg (I (C.program.lines g).op)
              (funext fun a : Fin (C.topology.arity g) => ?_)
            rw [hin_col a]
          rw [hmask, hb00_eq]
          have hact_col : C.program.trace I x (.gate g) +
              ((coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest).snd +
                (I (C.program.lines g).op fun a =>
                  C.program.trace I x (C.topology.wires g a) + (inLab g a).snd)) =
              (actRand (.gate g)).snd := by
            have hz2 : (coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩).snd =
                C.program.trace I x (.gate g) + rest.snd +
                  (I (C.program.lines g).op fun a =>
                    C.program.trace I x (C.topology.wires g a) + (inLab g a).snd) +
                  (actRand (.gate g)).snd := by
              dsimp only [coins, zeroSlot]
              rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_left rfl]
            simp only [Prod.snd_add, hz2]
            cases C.program.trace I x (.gate g) <;> cases rest.snd <;>
              cases (I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) + (inLab g a).snd) <;>
              cases (actRand (.gate g)).snd <;> rfl
          rw [dite_eq_left hEx]
          split_ifs with hb
          · simp only [Prod.fst_add, neg_add_rev]
            have hz1 : (coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩).fst =
                -(actRand (.gate g)).fst - rest.fst := by
              dsimp only [coins, zeroSlot]
              rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_left rfl]
              exact ite_eq_left hb
            ext
            · dsimp only; rw [hz1]; abel
            · exact hact_col
          · have hgk : coins.gateKey g = (actRand (.gate g)).fst := by
              dsimp only [coins, gateKey]
              rw [dite_eq_left hEx]
              exact ite_eq_right hb
            ext
            · dsimp only; exact hgk
            · exact hact_col
        · have hall_false : ∀ a, (inLab g a).snd = false := fun a =>
            Bool.eq_false_iff.mpr fun ht => hEx ⟨a, ht⟩
          have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
                F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
              else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
              ∑ a, F (inLab g a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hin_col a, hin_act a, hall_false a]
            rfl
          have hb00_eq : (I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) +
                  (hw (C.topology.wires g a)).actCol) =
              C.program.trace I x (.gate g) := by
            have harg : (I (C.program.lines g).op fun a =>
                C.program.trace I x (C.topology.wires g a) +
                  (hw (C.topology.wires g a)).actCol) =
                I (C.program.lines g).op fun a =>
                  C.program.trace I x ((C.program.lines g).wires a) := by
              refine congrArg (I (C.program.lines g).op)
                (funext fun a : Fin (C.topology.arity g) => ?_)
              rw [hin_col a, hall_false a, bool_add_false]
              rfl
            exact harg.trans (Program.lines_eval C.program I x g)
          rw [dite_eq_right hEx]
          set m := ∑ a, if !(hw (C.topology.wires g a)).actCol then
              F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
          set b := I (C.program.lines g).op fun a =>
            C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol
          have hm : m = ∑ a, F (inLab g a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩) := hmask
          have hb : b = C.program.trace I x (.gate g) := hb00_eq
          rw [hm, hb]
          simp only [↓reduceIte]
          ext
          · rfl
          · cases C.program.trace I x (.gate g) <;>
              cases (∑ a, F (inLab g a).fst (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd <;> rfl
  have hinact : ∀ g : Fin C.size,
      (∃ a, (inLab g a).snd = true) → (hw (.gate g)).inactiveKey = unusedK g := by
    intro g hEx
    let a₀ := Classical.choose hEx
    have ha₀_true : (inLab g a₀).snd = true := Classical.choose_spec hEx
    let rest := ∑ a' ∈ Finset.univ.erase a₀,
      if !(inLab g a').snd then F (inLab g a').fst (tw ⟨⟨g, fun _ => false⟩, a'⟩)
      else unusedSlot ⟨⟨g, fun _ => false⟩, a'⟩
    have hin_col : ∀ a, (hw (C.topology.wires g a)).actCol = (inLab g a).snd :=
      fun a => congrArg Prod.snd (hagree (C.topology.wires g a))
    have hin_act : ∀ a, (hw (C.topology.wires g a)).activeKey = (inLab g a).fst :=
      fun a => congrArg Prod.fst (hagree (C.topology.wires g a))
    change (hybWire C I F tw x coins (fun s => some (coins.zeroSlot s)) (.gate g)).inactiveKey =
      unusedK g
    rw [hybWire_gate]
    dsimp only
    have hmask : (∑ a, if !(hw (C.topology.wires g a)).actCol then
          F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
        else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
        coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      have ha₀_hw : (hw (C.topology.wires g a₀)).actCol = true := by
        rw [hin_col a₀]; exact ha₀_true
      simp only [ha₀_hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      dsimp only [rest]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).left
      rw [hin_col a, hin_act a]
      have hzero_a : coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩ =
          unusedSlot ⟨⟨g, fun _ => false⟩, a⟩ := by
        dsimp only [coins, zeroSlot]
        rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_right hane]
      simp only [hzero_a]
    have hb00_eq : (I (C.program.lines g).op fun a =>
          C.program.trace I x (C.topology.wires g a) +
            (hw (C.topology.wires g a)).actCol) =
        I (C.program.lines g).op fun a =>
          C.program.trace I x (C.topology.wires g a) + (inLab g a).snd := by
      refine congrArg (I (C.program.lines g).op)
        (funext fun a : Fin (C.topology.arity g) => ?_)
      rw [hin_col a]
    set b := I (C.program.lines g).op fun a =>
      C.program.trace I x (C.topology.wires g a) + (hw (C.topology.wires g a)).actCol
    set m := ∑ a, if !(hw (C.topology.wires g a)).actCol then
        F (hw (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
      else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
    have hm : m = coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩ + rest := hmask
    have hb : b = I (C.program.lines g).op fun a =>
      C.program.trace I x (C.topology.wires g a) + (inLab g a).snd := hb00_eq
    rw [hm, hb]
    split_ifs with hbeq
    · dsimp only [coins, gateKey]
      rw [dite_eq_left hEx, ite_eq_left hbeq]
    · have hz1 : (coins.zeroSlot ⟨⟨g, fun _ => false⟩, a₀⟩).fst = -unusedK g - rest.fst := by
        dsimp only [coins, zeroSlot]
        rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_left rfl]
        exact ite_eq_right hbeq
      simp only [Prod.fst_add, hz1]
      abel
  change simCoinsToFn C I F tw x (coins, fun g =>
      if h : ∃ a, (inLab g a).snd = true then unusedSlot ⟨⟨g, fun _ => false⟩, Classical.choose h⟩
      else actRand (.gate g)) =
    ((actRand, filler, decCoin), (inactKeyIn, unusedK, unusedSlot))
  dsimp only [simCoinsToFn]
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext w
    cases w with
    | input i => rfl
    | gate g =>
      dsimp only
      have hcol_g : ∀ a, (hw (C.topology.wires g a)).actCol = (inLab g a).snd :=
        fun a => congrArg Prod.snd (hagree (C.topology.wires g a))
      by_cases hEx : ∃ a, (inLab g a).snd = true
      · have hEx' : ∃ a, (hw (C.topology.wires g a)).actCol = true := by
          rcases hEx with ⟨a, ha⟩
          exact ⟨a, by rw [hcol_g a]; exact ha⟩
        change (if h : ∃ a, (hw (C.topology.wires g a)).actCol = true then
            ((hw (.gate g)).activeKey, (hw (.gate g)).actCol)
          else _) = actRand (.gate g)
        rw [dite_eq_left hEx']
        exact (hagree (.gate g)).trans (by rw [simActive_gate_eq_aux]; exact dite_eq_left hEx)
      · have hnot : ¬ ∃ a, (hw (C.topology.wires g a)).actCol = true := fun ⟨a, ha⟩ =>
          hEx ⟨a, by rw [← hcol_g a]; exact ha⟩
        change (if h : ∃ a, (hw (C.topology.wires g a)).actCol = true then
            ((hw (.gate g)).activeKey, (hw (.gate g)).actCol)
          else _) = actRand (.gate g)
        rw [dite_eq_right hnot, dite_eq_right hEx]
  · funext g
    dsimp only
    have hcol_g : ∀ a, (hw (C.topology.wires g a)).actCol = (inLab g a).snd :=
      fun a => congrArg Prod.snd (hagree (C.topology.wires g a))
    by_cases hEx : ∃ a, (inLab g a).snd = true
    · have hEx' : ∃ a, (hw (C.topology.wires g a)).actCol = true := by
        rcases hEx with ⟨a, ha⟩
        exact ⟨a, by rw [hcol_g a]; exact ha⟩
      change (if h : ∃ a, (hw (C.topology.wires g a)).actCol = true then
          (hw (.gate g)).inactiveKey else coins.gateKey g) = unusedK g
      rw [dite_eq_left hEx']
      exact hinact g hEx
    · have hnot : ¬ ∃ a, (hw (C.topology.wires g a)).actCol = true := fun ⟨a, ha⟩ =>
        hEx ⟨a, by rw [← hcol_g a]; exact ha⟩
      change (if h : ∃ a, (hw (C.topology.wires g a)).actCol = true then
          (hw (.gate g)).inactiveKey else coins.gateKey g) = unusedK g
      rw [dite_eq_right hnot]
      dsimp only [coins, gateKey]
      rw [dite_eq_right hEx]
  · funext ⟨⟨g, ρ⟩, a⟩
    dsimp only
    have hcol_g : ∀ a', (hw (C.topology.wires g a')).actCol = (inLab g a').snd :=
      fun a' => congrArg Prod.snd (hagree (C.topology.wires g a'))
    by_cases hρ : ρ = fun _ => false
    · subst hρ
      rw [ite_eq_left rfl]
      by_cases hEx : ∃ a', (inLab g a').snd = true
      · have hp : (fun a' => (hw (C.topology.wires g a')).actCol) =
            (fun a' => (inLab g a').snd) := funext hcol_g
        have hEx' : ∃ a', (hw (C.topology.wires g a')).actCol = true := by
          rcases hEx with ⟨a', ha'⟩
          exact ⟨a', by rw [hcol_g a']; exact ha'⟩
        change (if h : ∃ a', (hw (C.topology.wires g a')).actCol = true then
            if a = Classical.choose h then
              if h' : ∃ a'', (inLab g a'').snd = true then
                unusedSlot ⟨⟨g, fun _ => false⟩, Classical.choose h'⟩
              else actRand (.gate g)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
          else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
            unusedSlot ⟨⟨g, fun _ => false⟩, a⟩
        rw [dite_eq_left hEx', dite_eq_left hEx]
        have hch : Classical.choose hEx' = Classical.choose hEx := by
          have hc : ∀ (p q : Fin (C.topology.arity g) → Bool)
              (hp' : ∃ a', p a' = true) (hq' : ∃ a', q a' = true),
              p = q → Classical.choose hp' = Classical.choose hq' := by
            intro p q hp' hq' heq; subst heq; rfl
          exact hc _ _ hEx' hEx hp
        rw [hch]
        by_cases ha : a = Classical.choose hEx
        · subst ha; rw [ite_eq_left rfl]
        · rw [ite_eq_right ha]
          dsimp only [coins, zeroSlot]
          rw [ite_eq_left rfl, dite_eq_left hEx, ite_eq_right ha]
      · have hnot : ¬ ∃ a', (hw (C.topology.wires g a')).actCol = true := fun ⟨a', ha'⟩ =>
          hEx ⟨a', by rw [← hcol_g a']; exact ha'⟩
        change (if h : ∃ a', (hw (C.topology.wires g a')).actCol = true then
            if a = Classical.choose h then
              if h' : ∃ a'', (inLab g a'').snd = true then
                unusedSlot ⟨⟨g, fun _ => false⟩, Classical.choose h'⟩
              else actRand (.gate g)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
          else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
            unusedSlot ⟨⟨g, fun _ => false⟩, a⟩
        rw [dite_eq_right hnot]
        dsimp only [coins, zeroSlot]
        rw [ite_eq_left rfl, dite_eq_right hEx]
    · rw [ite_eq_right hρ]
      dsimp only [coins, zeroSlot]
      rw [ite_eq_right hρ]

private noncomputable def simCoinsEquiv [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) :
    HybCoins C K × (Fin C.size → K × Bool) ≃
      ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
        ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool)) where
  toFun := simCoinsToFn C I F tw x
  invFun := simCoinsInvFn C I F tw x
  left_inv := simCoinsToFn_left_inv C I F tw x
  right_inv := simCoinsToFn_right_inv C I F tw x

private theorem hybWire_end_eq_simCoins [AddCommGroup K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    (x : Fin n → Bool) (coins : HybCoins C K) (unusedSimGate : Fin C.size → K × Bool) :
    let actRand := (simCoinsEquiv C I F tw x (coins, unusedSimGate)).fst.fst
    let hw := hybWire C I F tw x coins (hybSlot00Over C coins (n + C.size))
    ∀ w, ((hw w).activeKey, (hw w).actCol) = simActive C.topology F tw actRand w := by
  intro actRand hw w
  have hslot : hybSlot00Over C coins (n + C.size) = fun s => some (coins.zeroSlot s) := by
    funext ⟨⟨g, _⟩, a⟩
    have hlt : (C.topology.wires g a).toNat < n + C.size := Wire.toNat_lt _
    simp [hybSlot00Over, hlt]
  have hhw : hw = hybWire C I F tw x coins (fun s => some (coins.zeroSlot s)) := by
    simp only [hw, hslot]
  let hw0 := hybWire C I F tw x coins (fun s => some (coins.zeroSlot s))
  suffices h : ∀ fuel w, wireFuel w ≤ fuel →
      ((hw0 w).activeKey, (hw0 w).actCol) = simActive C.topology F tw actRand w by
    rw [hhw]; exact h (wireFuel w) w le_rfl
  intro fuel
  induction fuel with
  | zero =>
    intro w hwf; cases w with
    | input i => rfl
    | gate g => simp [wireFuel] at hwf
  | succ fuel ih =>
    intro w hwf; cases w with
    | input i => rfl
    | gate g =>
      have hin : ∀ a, ((hw0 (C.topology.wires g a)).activeKey,
          (hw0 (C.topology.wires g a)).actCol) =
          simActive C.topology F tw actRand (C.topology.wires g a) := fun a =>
        ih _ (by have := wireFuel_input_lt C g a; simp only [wireFuel] at hwf; omega)
      rw [simActive_gate_eq_aux]
      dsimp only
      have hin_eq : ∀ a, simActive C.topology F tw actRand (C.topology.wires g a) =
          ((hw0 (C.topology.wires g a)).activeKey,
            (hw0 (C.topology.wires g a)).actCol) := fun a => (hin a).symm
      simp only [hin_eq]
      split_ifs with hEx
      · change ((hw0 (.gate g)).activeKey, (hw0 (.gate g)).actCol) =
          (simCoinsToFn C I F tw x (coins, unusedSimGate)).fst.fst (.gate g)
        dsimp only [simCoinsToFn]
        rw [dite_eq_left hEx]
      · have hall_false : ∀ a, (hw0 (C.topology.wires g a)).actCol = false := fun a =>
          Bool.eq_false_iff.mpr fun ht => hEx ⟨a, ht⟩
        have hmask : (∑ a, if !(hw0 (C.topology.wires g a)).actCol then
              F (hw0 (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩) =
            ∑ a, F (hw0 (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩) :=
          Finset.sum_congr rfl fun a _ => by simp [hall_false a]
        have hb00 : (I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) +
                (hw0 (C.topology.wires g a)).actCol) =
            C.program.trace I x (.gate g) := by
          have harg : (I (C.program.lines g).op fun a =>
              C.program.trace I x (C.topology.wires g a) +
                (hw0 (C.topology.wires g a)).actCol) =
              I (C.program.lines g).op fun a =>
                C.program.trace I x ((C.program.lines g).wires a) := by
            congr 1; funext a; rw [hall_false a, bool_add_false]; rfl
          exact harg.trans (Program.lines_eval C.program I x g)
        have hhw_g : hw0 (.gate g) =
            { actCol := (∑ a, F (hw0 (C.topology.wires g a)).activeKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd
              activeKey := -(∑ a, F (hw0 (C.topology.wires g a)).activeKey
                  (tw ⟨⟨g, fun _ => false⟩, a⟩)).fst
              inactiveKey := coins.gateKey g } := by
          dsimp only [hw0]
          rw [hybWire_gate]
          dsimp only
          set m := ∑ a, if !(hw0 (C.topology.wires g a)).actCol then
              F (hw0 (C.topology.wires g a)).activeKey (tw ⟨⟨g, fun _ => false⟩, a⟩)
            else coins.zeroSlot ⟨⟨g, fun _ => false⟩, a⟩
          set b := I (C.program.lines g).op fun a =>
            C.program.trace I x (C.topology.wires g a) +
              (hw0 (C.topology.wires g a)).actCol
          have hm : m = ∑ a, F (hw0 (C.topology.wires g a)).activeKey
              (tw ⟨⟨g, fun _ => false⟩, a⟩) := hmask
          have hb : b = C.program.trace I x (.gate g) := hb00
          rw [hm, hb]
          simp only [↓reduceIte]
          ext
          · cases C.program.trace I x (.gate g) <;>
              cases (∑ a, F (hw0 (C.topology.wires g a)).activeKey
                (tw ⟨⟨g, fun _ => false⟩, a⟩)).snd <;> rfl
          · rfl
          · rfl
        rw [hhw_g]

/-- **Final stage `n + C.size` of the typed hybrid equals `simGame3`.** -/
theorem hybridGame3_end [Fintype K] [Nonempty K] [AddCommGroup K]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (x : Fin n → Bool) (D : View3 C.topology K → ProbComp Bool) :
    ProbComp.eval (hybridGame3 C I F tw x D (n + C.size)) =
      ProbComp.eval (simGame3 C.topology F tw (C.eval I x) D) := by
  have hs : ProbComp.eval (simGame3 C.topology F tw (C.eval I x) D) =
      (PMF.uniformOfFintype
        ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool))).bind
        fun p => ProbComp.eval (D (simView3With C.topology F tw (C.eval I x)
          p.fst p.snd.fst p.snd.snd)) := by
    simp only [simGame3, simulate3, ProbComp.eval_bind, ProbComp.eval_uniform,
      bind_assoc, pure_bind]
    have hinner : ∀ a : Wire n C.size → K × Bool,
        ((PMF.uniformOfFintype (NonZeroRow C.topology → K × Bool)).bind fun b =>
          (PMF.uniformOfFintype (Fin m → Bool)).bind fun c =>
            ProbComp.eval (D (simView3With C.topology F tw (C.eval I x) a b c))) =
        (PMF.uniformOfFintype ((NonZeroRow C.topology → K × Bool) × (Fin m → Bool))).bind
          fun bc =>
            ProbComp.eval (D (simView3With C.topology F tw (C.eval I x) a bc.fst bc.snd)) :=
      fun a => by
        simpa only [Equiv.refl_apply] using
          PMF.uniformOfFintype_bind_bind_equiv
            (Equiv.refl ((NonZeroRow C.topology → K × Bool) × (Fin m → Bool)))
            fun bc =>
              ProbComp.eval (D (simView3With C.topology F tw (C.eval I x) a bc.fst bc.snd))
    simp_rw [hinner]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) ×
          (Fin m → Bool)))
        fun p =>
          ProbComp.eval (D (simView3With C.topology F tw (C.eval I x) p.fst p.snd.fst p.snd.snd))
  have h1 :
      ProbComp.eval (hybridGame3 C I F tw x D (n + C.size)) =
      (PMF.uniformOfFintype
        (((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
          ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool)))).bind fun q =>
        let p := (simCoinsEquiv C I F tw x).symm q
        ProbComp.eval (D (hybView3 C I F tw x (n + C.size) p.fst)) := by
    simp only [hybridGame3, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hconst :
        ((PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          ProbComp.eval (D (hybView3 C I F tw x (n + C.size) coins))) =
        (PMF.uniformOfFintype (HybCoins C K)).bind fun coins =>
          (PMF.uniformOfFintype (Fin C.size → K × Bool)).bind fun _ =>
            ProbComp.eval (D (hybView3 C I F tw x (n + C.size) coins)) := by
      congr 1; funext coins; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.symm_apply_apply] using
      PMF.uniformOfFintype_bind_bind_equiv (simCoinsEquiv C I F tw x) fun p =>
        ProbComp.eval (D (hybView3 C I F tw x (n + C.size) ((simCoinsEquiv C I F tw x).symm p).fst))
  have h2 :
      ProbComp.eval (simGame3 C.topology F tw (C.eval I x) D) =
      (PMF.uniformOfFintype
        (((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool)) ×
          ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool)))).bind fun q =>
        ProbComp.eval (D (simView3With C.topology F tw (C.eval I x)
          q.fst.fst q.fst.snd.fst q.fst.snd.snd)) := by
    rw [hs]
    have hconst :
        ((PMF.uniformOfFintype
          ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool))).bind
          fun p => ProbComp.eval (D (simView3With C.topology F tw (C.eval I x)
            p.fst p.snd.fst p.snd.snd))) =
        (PMF.uniformOfFintype
          ((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) × (Fin m → Bool))).bind
          fun p => (PMF.uniformOfFintype
            ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool))).bind fun _ =>
              ProbComp.eval (D (simView3With C.topology F tw (C.eval I x)
                p.fst p.snd.fst p.snd.snd)) := by
      congr 1; funext p; exact (PMF.bind_const _ _).symm
    rw [hconst]
    simpa only [Equiv.refl_apply] using
      PMF.uniformOfFintype_bind_bind_equiv
        (Equiv.refl (((Wire n C.size → K × Bool) × (NonZeroRow C.topology → K × Bool) ×
          (Fin m → Bool)) × ((Fin n → K) × (Fin C.size → K) × (Slot C.topology → K × Bool))))
        fun q => ProbComp.eval (D (simView3With C.topology F tw (C.eval I x)
          q.fst.fst q.fst.snd.fst q.fst.snd.snd))
  rw [h1, h2]
  congr 1
  funext q
  obtain ⟨⟨actRand, filler, decCoin⟩, ⟨inactKeyIn, unusedK, unusedSlot⟩⟩ := q
  refine congrArg (fun v => ProbComp.eval (D v)) ?_
  set p := (simCoinsEquiv C I F tw x).symm
    ((actRand, filler, decCoin), (inactKeyIn, unusedK, unusedSlot))
  have hp_eq : simCoinsEquiv C I F tw x p =
      ((actRand, filler, decCoin), (inactKeyIn, unusedK, unusedSlot)) :=
    (simCoinsEquiv C I F tw x).apply_symm_apply _
  have hagree : ∀ w,
      ((hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)) w).activeKey,
        (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)) w).actCol) =
      simActive C.topology F tw actRand w := by
    intro w
    have h := hybWire_end_eq_simCoins C I F tw x p.fst p.snd w
    have hact : (simCoinsEquiv C I F tw x (p.fst, p.snd)).fst.fst = actRand := by
      simpa only [Prod.eta] using congrArg (fun z => z.fst.fst) hp_eq
    simpa only [hact] using h
  have hcol : ∀ w, (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)) w).actCol =
      (simActive C.topology F tw actRand w).snd := fun w => congrArg Prod.snd (hagree w)
  have hkey : ∀ w, (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)) w).activeKey =
      (simActive C.topology F tw actRand w).fst := fun w => congrArg Prod.fst (hagree w)
  have hfiller : p.fst.filler = filler := rfl
  have hdec : p.fst.decCoin = decCoin := rfl
  have hactIn : p.fst.actIn = fun i => (actRand (.input i)).snd := rfl
  have hactKeyIn : p.fst.actKeyIn = fun i => (actRand (.input i)).fst := rfl
  simp only [hybView3, hybView3Of, simView3With]
  apply View3.ext
  · funext r
    have hhid : isHiddenAt C (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)))
          (n + C.size) r =
        !(decide (r.colours = fun a => (simActive C.topology F tw actRand
          (C.topology.wires r.gate a)).snd)) := by
      by_cases hmatch : r.colours = fun a => (simActive C.topology F tw actRand
          (C.topology.wires r.gate a)).snd
      · simp only [hmatch, decide_true, Bool.not_true, isHiddenAt, decide_eq_false_iff_not,
          not_exists, not_and]
        intro a hne _
        exact False.elim (hne (by rw [hcol, ← congrFun hmatch a]))
      · have hex : ∃ a, r.colours a ≠ (simActive C.topology F tw actRand
            (C.topology.wires r.gate a)).snd := by
          by_contra hall
          push Not at hall
          exact hmatch (funext hall)
        rcases hex with ⟨a, ha⟩
        simp only [hmatch, decide_false, Bool.not_false, isHiddenAt, decide_eq_true_eq]
        exact ⟨a, by rw [hcol]; exact ha, Wire.toNat_lt _⟩
    change (if isHiddenAt C (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)))
        (n + C.size) r = true then p.fst.filler r else _) = _
    rw [hhid]
    by_cases hmatch : r.colours = fun a => (simActive C.topology F tw actRand
        (C.topology.wires r.gate a)).snd
    · have hdec_true : decide (r.colours = fun a => (simActive C.topology F tw actRand
          (C.topology.wires r.gate a)).snd) = true := decide_eq_true hmatch
      simp only [hdec_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have houtVal : (I (C.program.lines r.gate).op fun a =>
          r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
            (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size))
              (C.topology.wires r.gate a)).actCol)) =
          C.program.trace I x (.gate r.gate) := by
        have harg : (I (C.program.lines r.gate).op fun a =>
            r.colours a + (C.program.trace I x (C.topology.wires r.gate a) +
              (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size))
                (C.topology.wires r.gate a)).actCol)) =
            I (C.program.lines r.gate).op fun a =>
              C.program.trace I x ((C.program.lines r.gate).wires a) := by
          congr 1; funext a
          rw [hcol, ← congrFun hmatch a]
          exact bool_add_cancel _ _
        exact harg.trans (Program.lines_eval C.program I x r.gate)
      rw [houtVal, bool_add_left_cancel]
      simp only [↓reduceIte, hkey, hcol, Prod.mk.eta]
      rw [ite_eq_left hmatch]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← congrFun hmatch a, ↓reduceIte]
    · simp only [hmatch, decide_false, Bool.not_false, ↓reduceIte, hfiller]
  · funext j
    change C.program.trace I x (C.outputs j) +
        (hybWire C I F tw x p.fst (hybSlot00Over C p.fst (n + C.size)) (C.outputs j)).actCol +
        p.fst.decCoin j =
      C.eval I x j + (simActive C.topology F tw actRand (C.topology.outputs j)).snd + decCoin j
    simp only [Circuit.eval, hcol, hdec]
    rfl
  · funext i
    change (p.fst.actKeyIn i, p.fst.actIn i) = simActive C.topology F tw actRand (.input i)
    simp only [hactKeyIn, hactIn, simActive_input]
  · exact hdec

/-- **Typed GRR3 PRF hybrid security theorem (`n + C.size` hops).** -/
theorem advantage_realGame3_simGame3_le [Fintype K] [Nonempty K] [AddCommGroup K]
    [Fintype T] [DecidableEq T]
    (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (htw : Function.Injective tw) (x : Fin n → Bool)
    (D : View3 C.topology K → ProbComp Bool) [NeZero (n + C.size)] :
    |((ProbComp.eval (realGame3 C I F tw x D) true).toReal -
        (ProbComp.eval (simGame3 C.topology F tw (C.eval I x) D) true).toReal)| ≤
      (n + C.size : ℝ) * PRF.advantage F (reduction3 C I F tw x D) := by
  have hhyb := Game.advantage_hybrid_average
    (fun j => ProbComp.eval (hybridGame3 C I F tw x D j))
    (n + C.size) (n + C.size) le_rfl
  have hreal :
      ((PMF.uniformOfFintype (Fin (n + C.size))).bind fun i : Fin (n + C.size) =>
        if (i : ℕ) < n + C.size then ProbComp.eval (hybridGame3 C I F tw x D i.val)
        else PMF.pure false) =
      ProbComp.eval (PRF.realExperiment F (reduction3 C I F tw x D)) := by
    simp only [reduction3, PRF.realExperiment, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    congr 1; funext i
    simp only [i.isLt, ↓reduceIte, ← eval_realExperiment_reduction3Step C I F tw x D i.val i.isLt]
    simp only [PRF.realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hideal :
      ((PMF.uniformOfFintype (Fin (n + C.size))).bind fun i : Fin (n + C.size) =>
        if (i : ℕ) < n + C.size then ProbComp.eval (hybridGame3 C I F tw x D (i.val + 1))
        else PMF.pure false) =
      ProbComp.eval (PRF.idealExperiment (reduction3 C I F tw x D)) := by
    simp only [reduction3, PRF.idealExperiment, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    congr 1; funext i
    simp only [i.isLt, ↓reduceIte, ← eval_idealExperiment_reduction3Step C I F tw htw x D i.val]
    simp only [PRF.idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [← hybridGame3_zero C I F tw x D, ← hybridGame3_end C I F tw x D]
  have hadv :
      |((ProbComp.eval (hybridGame3 C I F tw x D 0) true).toReal -
          (ProbComp.eval (hybridGame3 C I F tw x D (n + C.size)) true).toReal)| =
        (Game.advantage (ProbComp.eval (hybridGame3 C I F tw x D 0))
          (ProbComp.eval (hybridGame3 C I F tw x D (n + C.size))) : ℝ) := by
    rw [Game.coe_advantage]
    simp [Game.succProbability]
  rw [hadv, hhyb, hreal, hideal]
  simp [PRF.advantage]

end Typed

end Cslib.Crypto.Garbling.GRR3
