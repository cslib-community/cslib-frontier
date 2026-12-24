/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Local
public import CslibFrontier.Computability.Circuit.Topology
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.BooleanRing
import CslibFrontier.Computability.Circuit.Program

/-!
# Garbled circuits

A point-and-permute garbling of Boolean circuits over an arbitrary signature, in the style of Yao
[Yao1986] with the point-and-permute technique of Beaver, Micali and Rogaway
[BeaverMicaliRogaway1990], following the garbling-scheme syntax of Bellare, Hoang and Rogaway
[BellareHoangRogaway2012]: garble, encode, evaluate, decode.

Each wire `w` has two labels `(key (w, c), c)`, one for each *colour* `c : Bool`. The colour of
the label carrying bit `b` is `b + perm w`, for a secret permutation bit `perm w`. Labels live in
`K × Bool` for a finite additive group `K` of keys, and a keyed function
`F : K → T → K × Bool` (a PRF in the security analysis) masks the table. Each gate `g` has one
table row for each colour vector `ρ` of its arguments; the row holds the label of the gate's
output for the bits those colours encode, masked by `∑ k, F (key (w_k, ρ k)) (tw (ρ, k))`, where
`w_k` is the `k`-th argument wire and `tw` assigns a tweak to each argument slot of each row. For
binary gates this is a double encryption under the two argument keys. The evaluator holding one
label per argument wire selects the row named by their colours and removes the mask with their
keys; the decoding information is the permutation bit of each output wire.

Correctness (`Garbled.run_garbleWith`) holds for every keyed function `F`, tweak assignment `tw`,
choice of keys and permutation bits, and input. Evaluation follows every wire labelling that is a
fixed point of one evaluation round (`evaluate_eq_of_evalStep`), for every topology whose gates
read only earlier wires, since such a round is local (`isLocal_evalStep`); this also gives
correctness of the simulator. Garbling uses the circuit's
operations only through its truth tables; the table shape depends only on the topology.

## Main definitions

* `Cslib.Crypto.Garbling.Row`, `Cslib.Crypto.Garbling.Slot`: table rows and their argument slots.
* `Cslib.Crypto.Garbling.garbleTable`: the garbled table.
* `Cslib.Crypto.Garbling.Garbled`: table, input encoding and output decoding.
* `Cslib.Crypto.Garbling.garbleWith`, `Cslib.Crypto.Garbling.garble`: garbling with given keys
  and permutation bits, and with uniform ones.
* `Cslib.Crypto.Garbling.evaluate`, `Cslib.Crypto.Garbling.Garbled.run`: the pointwise evaluator
  and decoding runner.
* `Cslib.Crypto.Garbling.evaluateVec`, `Cslib.Crypto.Garbling.Garbled.runVec`: multi-output
  `Vector` evaluator and decoding runner sharing a single materialized wire table across outputs.
* `Cslib.Crypto.Garbling.wireTable`, `Cslib.Crypto.Garbling.evaluateImpl`,
  `Cslib.Crypto.Garbling.evaluateVecImpl`, `Cslib.Crypto.Garbling.Garbled.runVecImpl`:
  materialized `Vector`-backed wire table and compiled evaluators.

## Main results

* `Cslib.Crypto.Garbling.evaluate_eq_of_evalStep`: evaluation follows any consistent labelling.
* `Cslib.Crypto.Garbling.getElem_wireTable`, `Cslib.Crypto.Garbling.getElem_evaluateVec`,
  `Cslib.Crypto.Garbling.evaluate_eq_evaluateImpl`,
  `Cslib.Crypto.Garbling.evaluateVec_eq_evaluateVecImpl`,
  `Cslib.Crypto.Garbling.Garbled.runVec_eq_runVecImpl`: exact equivalence of `wireTable` and
  `@[csimp]` replacements for `evaluate`, `evaluateVec`, and `Garbled.runVec`.
* `Cslib.Crypto.Garbling.Garbled.run_garbleWith`,
  `Cslib.Crypto.Garbling.Garbled.run_of_mem_support`: correctness.

## References

* [A. C. Yao, *How to Generate and Exchange Secrets*][Yao1986]
* [D. Beaver, S. Micali, P. Rogaway, *The Round Complexity of Secure
  Protocols*][BeaverMicaliRogaway1990]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits

universe v

variable {σ : Signature.{v}} {n m s : ℕ}

/-- A row of a garbled table: a gate together with a colour for each of its arguments. -/
abbrev Row (τ : Circuit.Topology n m s) : Type := Σ g : Fin s, Fin (τ.arity g) → Bool

/-- An argument slot of a table row; each slot has its own tweak. -/
abbrev Slot (τ : Circuit.Topology n m s) : Type := Σ r : Row τ, Fin (τ.arity r.1)

variable {K T : Type}

/-- The input encoding: bit `b` of input `i` is the label of colour `b + perm (input i)`. -/
def inputEncoding {g : ℕ} (key : Wire n g × Bool → K) (perm : Wire n g → Bool) :
    Fin n → Bool → K × Bool :=
  fun i b => (key (.input i, b + perm (.input i)), b + perm (.input i))

/-- The output decoding information: the permutation bit of each output wire. -/
def outputDecoding (C : Circuit σ n m) (perm : Wire n C.size → Bool) : Fin m → Bool :=
  fun o => perm (C.outputs o)

/-- Encode an input with an input encoding. -/
def encode {L : Type} (e : Fin n → Bool → L) (x : Fin n → Bool) : Fin n → L := fun i => e i (x i)

/-- Decode output labels: the output bit is the colour plus the permutation bit. -/
def decode (d : Fin m → Bool) (Y : Fin m → K × Bool) : Fin m → Bool := fun o => (Y o).2 + d o

/-- The plaintext of a row: the label of the gate's output for the input bits that the row's
colours encode. -/
def plainRow (C : Circuit σ n m) (I : Interpretation σ Bool) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (r : Row C.topology) : K × Bool :=
  let b := I (C.program.lines r.1).op fun k => r.2 k + perm ((C.program.lines r.1).wires k)
  (key (.gate r.1, b + perm (.gate r.1)), b + perm (.gate r.1))

/-- A garbled circuit: its table, input encoding and output decoding. -/
structure Garbled (τ : Circuit.Topology n m s) (K : Type) where
  /-- The garbled table. -/
  table : Row τ → K × Bool
  /-- The label of each bit of each input. -/
  encoding : Fin n → Bool → K × Bool
  /-- The permutation bit of each output wire. -/
  decoding : Fin m → Bool

/-- The label of each wire that the evaluator holds on input `x`: the label of colour
`trace w + perm w`. -/
def activeLabel (C : Circuit σ n m) (I : Interpretation σ Bool) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (x : Fin n → Bool) (w : Wire n C.size) : K × Bool :=
  (key (w, C.program.trace I x w + perm w), C.program.trace I x w + perm w)

/-- The row named by the active colours of a gate's arguments holds the gate's active label. -/
theorem plainRow_trace (C : Circuit σ n m) (I : Interpretation σ Bool)
    (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool) (x : Fin n → Bool)
    (g : Fin C.size) :
    plainRow C I key perm ⟨g, fun k => (activeLabel C I key perm x (C.topology.wires g k)).2⟩ =
      activeLabel C I key perm x (.gate g) := by
  simp only [plainRow, activeLabel, Circuit.topology, add_assoc, BooleanRing.add_self, add_zero,
    ← C.program.trace_gate]

variable [AddCommGroup K]

/-- The mask of a row: the sum, over its arguments, of the keyed function at the argument's key
of the row's colour and the slot's tweak. -/
def rowMask (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (key : Wire n s × Bool → K) (r : Row τ) : K × Bool :=
  ∑ k, F (key (τ.wires r.1 k, r.2 k)) (tw ⟨r, k⟩)

/-- The garbled table: each row's plaintext plus its mask. -/
def garbleTable (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool) :
    Row C.topology → K × Bool :=
  fun r => plainRow C I key perm r + rowMask C.topology F tw key r

/-- Garble a circuit with the given keys and permutation bits. -/
def garbleWith (C : Circuit σ n m) (I : Interpretation σ Bool) (F : K → T → K × Bool)
    (tw : Slot C.topology → T) (key : Wire n C.size × Bool → K) (perm : Wire n C.size → Bool) :
    Garbled C.topology K where
  table := garbleTable C I F tw key perm
  encoding := inputEncoding key perm
  decoding := outputDecoding C perm

/-- Garble a circuit with uniform keys and permutation bits. -/
noncomputable def garble [Fintype K] [Nonempty K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T) :
    ProbComp (Garbled C.topology K) := do
  let key ← ProbComp.uniform (Wire n C.size × Bool → K)
  let perm ← ProbComp.uniform (Wire n C.size → Bool)
  return garbleWith C I F tw key perm

/-- One round of evaluation: an input reads its label, and a gate reads the row named by the
colours of its arguments' labels and removes the mask with their keys. -/
def evalStep (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (table : Row τ → K × Bool) (X : Fin n → K × Bool) (labels : Wire n s → K × Bool) :
    Wire n s → K × Bool
  | .input i => X i
  | .gate g =>
    table ⟨g, fun k => (labels (τ.wires g k)).2⟩ -
      ∑ k, F (labels (τ.wires g k)).1 (tw ⟨⟨g, fun k => (labels (τ.wires g k)).2⟩, k⟩)

/-- Evaluate a garbled table on input labels: `n + s` rounds from the zero labelling, which reach
every wire of an ordered topology, then read the output wires. -/
def evaluate (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (table : Row τ → K × Bool) (X : Fin n → K × Bool) : Fin m → K × Bool :=
  fun o => (evalStep τ F tw table X)^[n + s] 0 (τ.outputs o)

/-- Materialize all `m` output labels of `evaluate τ F tw table X` into a `Vector`.
Unlike pointwise `evaluate` (which Lean's compiler arity-lifts in the output index), compiled
`evaluateVec` builds the wire table once across all `m` outputs. -/
def evaluateVec (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (table : Row τ → K × Bool) (X : Fin n → K × Bool) : Vector (K × Bool) m :=
  Vector.ofFn (evaluate τ F tw table X)

/-- Entry `o` of `evaluateVec` is `evaluate` at output `o`. -/
theorem getElem_evaluateVec (τ : Circuit.Topology n m s) (F : K → T → K × Bool)
    (tw : Slot τ → T) (table : Row τ → K × Bool) (X : Fin n → K × Bool) (o : ℕ) (ho : o < m) :
    (evaluateVec τ F tw table X)[o] = evaluate τ F tw table X ⟨o, ho⟩ :=
  Vector.getElem_ofFn _

/-- On an ordered topology, an evaluation round is local: a gate reads only the labels of its
arguments, which have lower wire numbers. -/
theorem isLocal_evalStep {τ : Circuit.Topology n m s} (hτ : τ.IsOrdered) (F : K → T → K × Bool)
    (tw : Slot τ → T) (table : Row τ → K × Bool) (X : Fin n → K × Bool) :
    IsLocal (evalStep τ F tw table X) := by
  intro A B w h
  cases w with
  | input i => rfl
  | gate g =>
    exact congrArg (fun a : Fin (τ.arity g) → K × Bool =>
      table ⟨g, fun k => (a k).2⟩ - ∑ k, F (a k).1 (tw ⟨⟨g, fun k => (a k).2⟩, k⟩))
      (funext fun k => h _ (hτ g k))

/-- On an ordered topology, evaluation follows every wire labelling `A` that one evaluation
round leaves unchanged: the evaluated output labels are those of `A`. -/
theorem evaluate_eq_of_evalStep {τ : Circuit.Topology n m s} (hτ : τ.IsOrdered)
    (F : K → T → K × Bool) (tw : Slot τ → T) (table : Row τ → K × Bool) (X : Fin n → K × Bool)
    (A : Wire n s → K × Bool) (hA : ∀ w, evalStep τ F tw table X A w = A w) :
    evaluate τ F tw table X = A ∘ τ.outputs :=
  funext fun o =>
    congrFun ((isLocal_evalStep hτ F tw table X).iterate_eq_of_isFixed 0 (funext hA)) (τ.outputs o)

/-- Removing the mask with the active labels of the arguments gives the gate's active label. -/
theorem evalStep_activeLabel (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (x : Fin n → Bool) (w : Wire n C.size) :
    evalStep C.topology F tw (garbleTable C I F tw key perm) (encode (inputEncoding key perm) x)
        (activeLabel C I key perm x) w = activeLabel C I key perm x w := by
  cases w with
  | input i => rfl
  | gate g =>
    simp only [evalStep, garbleTable, rowMask]
    rw [← plainRow_trace C I key perm x g]
    exact add_sub_cancel_right _ _

end Cslib.Crypto.Garbling
end

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits

private def isOrderedBool {n m s : ℕ} (τ : Circuit.Topology n m s) : Bool :=
  decide (∀ g : Fin s, ∀ k : Fin (τ.arity g), (τ.wires g k).toNat < n + g.val)

private theorem isOrderedBool_eq_true_iff {n m s : ℕ} (τ : Circuit.Topology n m s) :
    isOrderedBool τ = true ↔ τ.IsOrdered := by
  simp only [isOrderedBool, decide_eq_true_eq, Circuit.Topology.IsOrdered, Wire.toNat_gate]

private def topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α) :
    (rem i : ℕ) → i + rem = n + s → Vector α i → Vector α (n + s)
  | 0, _, hi, acc => acc.cast hi
  | rem + 1, i, hi, acc =>
    let read : Wire n s → α := fun w =>
      let idx := w.toNat
      if h : idx < i then acc[idx] else init
    let val := step read (Wire.ofNat i (by omega))
    topoTable step init rem (i + 1) (by omega) (acc.push val)

private theorem getElem_topoTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLoc : IsLocal step) {A : Wire n s → α} (hA : step A = A) :
    ∀ (rem i : ℕ) (hi : i + rem = n + s) (acc : Vector α i),
      (∀ j (hj : j < i), acc[j] = A (Wire.ofNat j (by omega))) →
      ∀ j (hj : j < n + s),
        (topoTable step init rem i hi acc)[j] = A (Wire.ofNat j hj)
  | 0, i, hi, acc, hacc, j, hj => by
    simpa [topoTable] using hacc j (by omega)
  | rem + 1, i, hi, acc, hacc, j, hj => by
    dsimp only [topoTable]
    refine getElem_topoTable step init hLoc hA rem (i + 1) (by omega) _ (fun k hk => ?_) j hj
    by_cases hlt : k < i
    · rw [Vector.getElem_push_lt hlt]
      exact hacc k hlt
    · have hkeq : k = i := by omega
      subst hkeq
      rw [Vector.getElem_push_eq, ← congrFun hA]
      refine hLoc _ A (Wire.ofNat k (by omega)) fun v hv => ?_
      have hlt' : v.toNat < k := by
        simpa only [Wire.toNat_ofNat] using hv
      simp only [hlt', ↓reduceDIte, hacc v.toNat hlt', Wire.ofNat_toNat]

private def roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ℕ → Vector α (n + s) → Vector α (n + s)
  | 0, cur => cur
  | r + 1, cur =>
    let read : Wire n s → α := fun w => cur[w.toNat]'w.toNat_lt
    roundsTable step r
      (Vector.ofFn fun idx : Fin (n + s) => step read (Wire.ofNat idx.val idx.isLt))

private theorem getElem_roundsTable {α : Type*} {n s : ℕ}
    (step : (Wire n s → α) → Wire n s → α) :
    ∀ (r : ℕ) (cur : Vector α (n + s)) (w : Wire n s),
      (roundsTable step r cur)[w.toNat]'w.toNat_lt =
        step^[r] (fun v => cur[v.toNat]'v.toNat_lt) w
  | 0, cur, w => rfl
  | r + 1, cur, w => by
    rw [roundsTable, getElem_roundsTable step r, Function.iterate_succ_apply]
    exact congrFun (congrArg (step^[r]) (funext fun v => by
      simp only [Vector.getElem_ofFn, Wire.ofNat_toNat])) w

/-- Materialize `n + s` rounds of `step` from the constant `init` labelling into a `Vector`
indexed by wire number.

* **Ordered fast path (`τ.IsOrdered`):** checks `τ.IsOrdered` in `O(s + ∑ g, τ.arity g)` wire
  comparisons and runs a single forward pass (`O(n + s)` `step` invocations, reading
  `∑ g, τ.arity g` argument wires in `O(n + s + ∑ g, τ.arity g)` table operations), substituting
  `init` for any wire at or above the current index. Agreement with the `n + s`-round synchronous
  iteration `step^[n + s] (fun _ => init)` requires `IsLocal step` (`getElem_wireTable`), since a
  non-local step reading a higher-numbered wire observes `init` in a single pass rather than that
  wire's updated value across synchronous rounds.
* **Unordered fallback (`¬ τ.IsOrdered`):** runs `n + s` materialized synchronous `Vector` rounds
  (`O((n + s) ^ 2)` `step` invocations and `O((n + s) * (n + s + ∑ g, τ.arity g))` table
  operations), matching `step^[n + s] (fun _ => init)` unconditionally.

Actual wall-clock time additionally depends on the per-wire work of `step`. -/
def wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α) : Vector α (n + s) :=
  if isOrderedBool τ then
    topoTable step init (n + s) 0 (Nat.zero_add _) ⟨Array.emptyWithCapacity (n + s), rfl⟩
  else
    roundsTable step (n + s) (Vector.replicate (n + s) init)

/-- Reading `wireTable τ step init` at any wire agrees with `step^[n + s] (fun _ => init)`
whenever `step` is local on ordered topologies. -/
theorem getElem_wireTable {α : Type*} {n m s : ℕ} (τ : Circuit.Topology n m s)
    (step : (Wire n s → α) → Wire n s → α) (init : α)
    (hLocal : τ.IsOrdered → IsLocal step) (w : Wire n s) :
    (wireTable τ step init)[w.toNat]'w.toNat_lt = step^[n + s] (fun _ => init) w := by
  unfold wireTable
  split_ifs with h
  · have hLoc := hLocal ((isOrderedBool_eq_true_iff τ).mp h)
    have hfix := hLoc.isFixed_iterate (fun _ => init)
    simpa only [Wire.ofNat_toNat] using
      getElem_topoTable step init hLoc hfix (n + s) 0 (Nat.zero_add _)
        ⟨Array.emptyWithCapacity (n + s), rfl⟩ (fun _ hj => absurd hj (Nat.not_lt_zero _))
        w.toNat w.toNat_lt
  · simpa only [Vector.getElem_replicate] using
      getElem_roundsTable step (n + s) (Vector.replicate (n + s) init) w

/-- Pointwise compiler implementation of `evaluate`. Because Lean's compiler arity-lifts the
returned `Fin m → K × Bool` function, each individual output lookup materializes `wireTable` once
(avoiding exponential closure nesting per lookup); use `evaluateVec` or `Garbled.runVec` to build
the wire table once and share it across all `m` outputs. -/
def evaluateImpl {n m s : ℕ} {K T : Type} [AddCommGroup K]
    (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (table : Row τ → K × Bool) (X : Fin n → K × Bool) : Fin m → K × Bool :=
  let labels := wireTable τ (evalStep τ F tw table X) 0
  fun o => labels[(τ.outputs o).toNat]'(τ.outputs o).toNat_lt

/-- Compiled code replaces pointwise `evaluate` with `evaluateImpl`, avoiding exponential closure
nesting on each output lookup. -/
@[csimp] theorem evaluate_eq_evaluateImpl : @evaluate = @evaluateImpl := by
  funext n m s K T _ τ F tw table X o
  exact (getElem_wireTable τ (evalStep τ F tw table X) 0
    (fun hτ => isLocal_evalStep hτ F tw table X) (τ.outputs o)).symm

/-- Materialized compiler implementation of `evaluateVec`, building `wireTable` once and reading
all `m` output labels into a `Vector`. -/
def evaluateVecImpl {n m s : ℕ} {K T : Type} [AddCommGroup K]
    (τ : Circuit.Topology n m s) (F : K → T → K × Bool) (tw : Slot τ → T)
    (table : Row τ → K × Bool) (X : Fin n → K × Bool) : Vector (K × Bool) m :=
  let labels := wireTable τ (evalStep τ F tw table X) 0
  Vector.ofFn fun o => labels[(τ.outputs o).toNat]'(τ.outputs o).toNat_lt

/-- Compiled code replaces `evaluateVec` with `evaluateVecImpl`, sharing one materialized wire
table across all `m` output reads. -/
@[csimp] theorem evaluateVec_eq_evaluateVecImpl : @evaluateVec = @evaluateVecImpl := by
  funext n m s K T _ τ F tw table X
  rw [evaluateVec, evaluate_eq_evaluateImpl]
  rfl

end Cslib.Crypto.Garbling
end

@[expose] public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits

universe v

variable {σ : Signature.{v}} {n m s : ℕ} {K T : Type} [AddCommGroup K]

/-- Evaluate a garbled circuit on an input and decode the result (pointwise in the output index;
use `Garbled.runVec` to share one wire-table evaluation across all `m` outputs). -/
def Garbled.run {τ : Circuit.Topology n m s} (G : Garbled τ K) (F : K → T → K × Bool)
    (tw : Slot τ → T) (x : Fin n → Bool) : Fin m → Bool :=
  decode G.decoding (evaluate τ F tw G.table (encode G.encoding x))

/-- Evaluate a garbled circuit on an input and materialize all `m` decoded output bits into a
`Vector`, building the wire table once across all outputs. -/
def Garbled.runVec {τ : Circuit.Topology n m s} (G : Garbled τ K) (F : K → T → K × Bool)
    (tw : Slot τ → T) (x : Fin n → Bool) : Vector Bool m :=
  Vector.ofFn (G.run F tw x)

end Cslib.Crypto.Garbling
end

public section

namespace Cslib.Crypto.Garbling

open Cslib.Circuits

/-- Materialized compiler implementation of `Garbled.runVec`, evaluating the wire table once via
`evaluateVec` and decoding all `m` outputs into a `Vector`. -/
def Garbled.runVecImpl {n m s : ℕ} {K T : Type} [AddCommGroup K] {τ : Circuit.Topology n m s}
    (G : Garbled τ K) (F : K → T → K × Bool) (tw : Slot τ → T) (x : Fin n → Bool) :
    Vector Bool m :=
  let y := evaluateVec τ F tw G.table (encode G.encoding x)
  Vector.ofFn fun o => (y[o.val]'o.isLt).2 + G.decoding o

/-- Compiled code replaces `Garbled.runVec` with `Garbled.runVecImpl`, sharing one wire-table
evaluation across all `m` decoded outputs. -/
@[csimp] theorem Garbled.runVec_eq_runVecImpl : @Garbled.runVec = @Garbled.runVecImpl := by
  funext n m s K T _ τ G F tw x
  simp only [Garbled.runVec, Garbled.runVecImpl, Garbled.run, getElem_evaluateVec, Fin.eta]
  rfl

universe v

variable {σ : Signature.{v}} {n m s : ℕ} {K T : Type} [AddCommGroup K]

/-- **Correctness**: evaluating a garbled circuit on an encoded input and decoding gives the
circuit's output, for every keyed function, tweak assignment, keys and permutation bits. -/
theorem Garbled.run_garbleWith (C : Circuit σ n m) (I : Interpretation σ Bool)
    (F : K → T → K × Bool) (tw : Slot C.topology → T) (key : Wire n C.size × Bool → K)
    (perm : Wire n C.size → Bool) (x : Fin n → Bool) :
    (garbleWith C I F tw key perm).run F tw x = C.eval I x := by
  have h := evaluate_eq_of_evalStep C.isOrdered_topology F tw (garbleTable C I F tw key perm)
    (encode (inputEncoding key perm) x) (activeLabel C I key perm x)
    (evalStep_activeLabel C I F tw key perm x)
  funext o
  simp only [Garbled.run, garbleWith, h, decode, outputDecoding, Function.comp_apply, activeLabel,
    Circuit.eval]
  change C.program.trace I x (C.outputs o) + perm (C.outputs o) + perm (C.outputs o) =
    C.program.trace I x (C.outputs o)
  rw [add_assoc, BooleanRing.add_self, add_zero]

/-- **Correctness** of the randomized garbling: every garbled circuit it can output evaluates
correctly on every input. -/
theorem Garbled.run_of_mem_support [Fintype K] [Nonempty K] (C : Circuit σ n m)
    (I : Interpretation σ Bool) (F : K → T → K × Bool) (tw : Slot C.topology → T)
    {G : Garbled C.topology K} (hG : G ∈ (ProbComp.eval (garble C I F tw)).support)
    (x : Fin n → Bool) : G.run F tw x = C.eval I x := by
  simp only [garble, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hG
  obtain ⟨key, -, perm, -, rfl⟩ := hG
  exact run_garbleWith C I F tw key perm x

end Cslib.Crypto.Garbling
end
