/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.NNReal.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ripple-Counter Majority Circuit and Elementary Product Security Bounds

This module builds an explicit Boolean majority circuit over `majWidth κ = 6 * κ + 1` Boolean
inputs using only `XOR`-with-constant and `2`-input `AND` gates, together with the two elementary
product bounds used in the unconditional UC committed-OT proof:

* **Majority circuit (`majCircuit κ`):** accumulates the Hamming weight of `m = 6 * κ + 1` input
  bits in a `w = Nat.log2 m + 1`-bit binary ripple counter (`addBit`, 1 AND + 1 XOR per bit) and
  compares the `w`-bit counter against the odd-majority threshold `majThreshold κ = 3 * κ + 1`
  (`geConst`, 1 AND per bit). Total AND gates: `m * w + w = O(κ log κ)`.
* **Constraint soundness (`wire_eq_evalWires_of_constraints`):** every wire assignment matching the
  inputs and satisfying all XOR and AND gate constraints agrees with `evalMajCircuit κ zs` on the
  output wire.
* **Elementary product security bounds:**
  * Privacy: `(6 * κ + 1 : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (2 * κ + 4) ≤ (2 : ℝ≥0)⁻¹ ^ κ`.
  * Soundness: `((3 : ℝ≥0) / 4) ^ (3 * κ + 1) ≤ (2 : ℝ≥0)⁻¹ ^ κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.majWidth`, `majThreshold`, `privRep`, `majBitWidth`: committed-OT
  block count `6 * κ + 1`, majority threshold `3 * κ + 1`, privacy-amplification repetition count
  `2 * κ + 4`, and counter bit width `Nat.log2 (6 * κ + 1) + 1`.
* `Cslib.Crypto.Protocols.UC.MajGate`, `MajCircuit`, `majCircuit`, `majCircuitMaxGates`:
  topologically ordered XOR/AND gate representation of the ripple-counter majority circuit.
* `Cslib.Crypto.Protocols.UC.evalMajGate`, `evalMajWires`, `evalMajCircuit`: gate and circuit
  evaluation.

## Main results

* `Cslib.Crypto.Protocols.UC.majCircuit_wf`, `majCircuit_gates_le`, `majCircuit_andCount`:
  topological well-formedness, quadratic gate-count bound, and exact `m * w + w` AND-gate count.
* `Cslib.Crypto.Protocols.UC.evalMajCircuit_eq_of_majority`: if at least `3 * κ + 1` inputs equal
  `b`, then `evalMajCircuit κ zs = b`.
* `Cslib.Crypto.Protocols.UC.wire_eq_evalWires_of_constraints`: any assignment satisfying all
  XOR and AND constraints forces the output wire to equal `evalMajCircuit κ zs`.
* `Cslib.Crypto.Protocols.UC.privacy_product_bound`,
  `Cslib.Crypto.Protocols.UC.soundness_product_bound`: elementary product bounds for privacy and
  soundness.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal

/-! ### Security parameters -/

/-- Number of Stage-2 majority blocks at security parameter `κ` (`6 * κ + 1`, odd). -/
abbrev majWidth (κ : ℕ) : ℕ := 6 * κ + 1

/-- Strict majority threshold for `majWidth κ = 6 * κ + 1` blocks (`3 * κ + 1`). -/
abbrev majThreshold (κ : ℕ) : ℕ := 3 * κ + 1

/-- Number of Stage-1 XOR privacy-amplification pairs per block (`2 * κ + 4`). -/
abbrev privRep (κ : ℕ) : ℕ := 2 * κ + 4

/-- Bit width of the binary ripple counter (`Nat.log2 (6 * κ + 1) + 1`). -/
abbrev majBitWidth (κ : ℕ) : ℕ := Nat.log2 (majWidth κ) + 1

/-- Explicit quadratic upper bound on `(majCircuit κ).gates.length`. -/
abbrev majCircuitMaxGates (κ : ℕ) : ℕ :=
  2 + (2 * majWidth κ + 4) * (majWidth κ + 1)

/-! ### Gate and circuit representation -/

/-- One gate in a topologically ordered XOR/AND circuit over wire indices `ℕ`. -/
inductive MajGate : Type
  /-- `wire dst = (srcs.foldl (· ^^ wire ·) false) ^^ const`. -/
  | xor (dst : ℕ) (srcs : List ℕ) (const : Bool)
  /-- `wire dst = wire a && wire b`. -/
  | and (dst a b : ℕ)
  deriving DecidableEq, Repr

/-- Output wire index produced by a `MajGate`. -/
@[expose] def MajGate.dst : MajGate → ℕ
  | .xor dst _ _ => dst
  | .and dst _ _ => dst

/-- Input wire indices read by a `MajGate`. -/
@[expose] def MajGate.inputs : MajGate → List ℕ
  | .xor _ srcs _ => srcs
  | .and _ a b => [a, b]

/-- Whether a gate is an `AND` gate. -/
@[expose] def MajGate.isAnd : MajGate → Bool
  | .xor _ _ _ => false
  | .and _ _ _ => true

/-- Evaluate one `MajGate` against a wire-value assignment `w`. -/
@[expose] def evalMajGate (w : ℕ → Bool) : MajGate → Bool
  | .xor _ srcs c => srcs.foldl (fun acc i => acc ^^ w i) false ^^ c
  | .and _ a b => w a && w b

/-- A flat topologically ordered XOR/AND circuit with `numInputs` input wires `0 .. numInputs - 1`,
gate list `gates` defining wires `numInputs .. numInputs + gates.length - 1`, and designated
output wire `outWire`. -/
structure MajCircuit : Type where
  /-- Number of input wires `0, ..., numInputs - 1`. -/
  numInputs : ℕ
  /-- Topologically ordered gates (gate `g` outputs wire `numInputs + g`). -/
  gates : List MajGate
  /-- Output wire index (`< numInputs + gates.length`). -/
  outWire : ℕ
  deriving DecidableEq, Repr

/-- Incremental builder state accumulating gates in reverse order for `O(1)` append. -/
private structure CircBuilder : Type where
  nextWire : ℕ
  revGates : List MajGate

private def CircBuilder.emit (b : CircBuilder) (g : MajGate) : ℕ × CircBuilder :=
  (b.nextWire, { nextWire := b.nextWire + 1, revGates := g :: b.revGates })

private def CircBuilder.emitXor (b : CircBuilder) (srcs : List ℕ) (c : Bool) : ℕ × CircBuilder :=
  b.emit (.xor b.nextWire srcs c)

private def CircBuilder.emitAnd (b : CircBuilder) (x y : ℕ) : ℕ × CircBuilder :=
  b.emit (.and b.nextWire x y)

/-- Add a single carry-in bit wire `carry` into a little-endian binary accumulator `acc` (1 XOR + 1
AND gate per bit), returning the updated accumulator wires. -/
private def buildAddBit (b : CircBuilder) (acc : List ℕ) (carry : ℕ) : List ℕ × CircBuilder :=
  match acc with
  | [] => ([], b)
  | a :: rest =>
    let (s, b1) := b.emitXor [a, carry] false
    let (c', b2) := b1.emitAnd a carry
    let (rest', b3) := buildAddBit b2 rest c'
    (s :: rest', b3)

/-- Accumulate input wires `0, 1, ..., n - 1` into a `w`-bit little-endian counter `acc`. -/
private def buildCount (b : CircBuilder) (acc : List ℕ) : ℕ → List ℕ × CircBuilder
  | 0 => (acc, b)
  | n + 1 =>
    let (acc1, b1) := buildCount b acc n
    buildAddBit b1 acc1 n

/-- Compare little-endian binary accumulator `acc` against the low bits of constant `t` (starting
from bit position `pos` with incoming `ge` wire representing `low ≥ t % 2^pos`), emitting 1 AND
gate per bit. -/
private def buildGeConst (b : CircBuilder) (t : ℕ) (pos : ℕ) (ge : ℕ) :
    List ℕ → ℕ × CircBuilder
  | [] => (ge, b)
  | a :: rest =>
    if t.testBit pos then
      let (ge', b1) := b.emitAnd a ge
      buildGeConst b1 t (pos + 1) ge' rest
    else
      let (na, b1) := b.emitXor [a] true
      let (ng, b2) := b1.emitXor [ge] true
      let (p, b3) := b2.emitAnd na ng
      let (ge', b4) := b3.emitXor [p] true
      buildGeConst b4 t (pos + 1) ge' rest

/-- Elementary ripple-counter majority circuit over `majWidth κ = 6 * κ + 1` Boolean inputs with
threshold `majThreshold κ = 3 * κ + 1`. -/
def majCircuit (κ : ℕ) : MajCircuit :=
  let m := majWidth κ
  let w := majBitWidth κ
  let b0 : CircBuilder := { nextWire := m, revGates := [] }
  let (zeroW, b1) := b0.emitXor [] false
  let (acc, b2) := buildCount b1 (List.replicate w zeroW) m
  let (oneW, b3) := b2.emitXor [] true
  let (outW, b4) := buildGeConst b3 (majThreshold κ) 0 oneW acc
  { numInputs := m, gates := b4.revGates.reverse, outWire := outW }

/-- Evaluate a list of gates sequentially starting from an input wire assignment `w`. -/
@[expose] def evalGatesList (w : ℕ → Bool) : List MajGate → (ℕ → Bool)
  | [] => w
  | g :: gs => evalGatesList (Function.update w g.dst (evalMajGate w g)) gs

/-- Full wire assignment produced by evaluating `c` on input bits `zs : ℕ → Bool`. -/
@[expose] def evalMajWires (c : MajCircuit) (zs : ℕ → Bool) : ℕ → Bool :=
  evalGatesList zs c.gates

/-- Boolean output of `majCircuit κ` on input bits `zs : ℕ → Bool`. -/
@[expose] def evalMajCircuit (κ : ℕ) (zs : ℕ → Bool) : Bool :=
  evalMajWires (majCircuit κ) zs (majCircuit κ).outWire

/-! ### Well-formedness and gate-count bounds -/

private structure BuilderWF (m : ℕ) (b : CircBuilder) : Prop where
  len_eq : m + b.revGates.length = b.nextWire
  gate_ok : ∀ (idx : ℕ) (h : idx < b.revGates.reverse.length),
    let g := b.revGates.reverse[idx]'h
    g.dst = m + idx ∧ ∀ x ∈ g.inputs, x < m + idx

private theorem builderWF_init (m : ℕ) : BuilderWF m ⟨m, []⟩ :=
  ⟨by simp, fun _ h => by simp at h⟩

private theorem builderWF_emit {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    {g : MajGate} (hdst : g.dst = b.nextWire) (hin : ∀ x ∈ g.inputs, x < b.nextWire) :
    BuilderWF m (b.emit g).2 := by
  refine ⟨by simp [CircBuilder.emit, ← hwf.len_eq]; omega, fun idx hidx => ?_⟩
  simp only [CircBuilder.emit, List.reverse_cons] at hidx ⊢
  by_cases hlt : idx < b.revGates.reverse.length
  · simp only [List.getElem_append_left hlt]
    exact hwf.gate_ok idx hlt
  · have hlen : b.revGates.reverse.length = b.revGates.length := List.length_reverse
    have heq : idx = b.revGates.reverse.length := by
      simp only [List.length_append, List.length_singleton] at hidx; omega
    subst heq
    rw [List.getElem_append_right le_rfl]
    simp only [Nat.sub_self, List.getElem_cons_zero, hlen, hwf.len_eq]
    exact ⟨hdst, hin⟩

private theorem builderWF_emitXor {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    {srcs : List ℕ} {c : Bool} (hin : ∀ x ∈ srcs, x < b.nextWire) :
    BuilderWF m (b.emitXor srcs c).2 :=
  builderWF_emit hwf rfl hin

private theorem builderWF_emitAnd {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    {x y : ℕ} (hx : x < b.nextWire) (hy : y < b.nextWire) :
    BuilderWF m (b.emitAnd x y).2 :=
  builderWF_emit hwf rfl fun z hz => by
    simp only [MajGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption

private theorem buildAddBit_spec {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    {acc : List ℕ} {carry : ℕ}
    (hacc : ∀ a ∈ acc, a < b.nextWire) (hc : carry < b.nextWire) :
    let res := buildAddBit b acc carry
    BuilderWF m res.2 ∧
      res.1.length = acc.length ∧
      res.2.nextWire = b.nextWire + 2 * acc.length ∧
      (res.2.revGates.countP MajGate.isAnd) =
        b.revGates.countP MajGate.isAnd + acc.length ∧
      (∀ x ∈ res.1, x < res.2.nextWire) := by
  induction acc generalizing b carry with
  | nil =>
    exact ⟨hwf, rfl, by simp [buildAddBit], by simp [buildAddBit], fun _ h => by cases h⟩
  | cons a rest ih =>
    dsimp only [buildAddBit]
    set sP := b.emitXor [a, carry] false
    set cP := sP.2.emitAnd a carry
    have ha : a < b.nextWire := hacc a (List.mem_cons_self ..)
    have hwf1 : BuilderWF m sP.2 := builderWF_emitXor hwf fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    have hs1 : sP.1 = b.nextWire := rfl
    have h1nw : sP.2.nextWire = b.nextWire + 1 := rfl
    have hwf2 : BuilderWF m cP.2 := builderWF_emitAnd hwf1 (by omega) (by omega)
    have hc1 : cP.1 = sP.2.nextWire := rfl
    have h2nw : cP.2.nextWire = b.nextWire + 2 := by
      change sP.2.nextWire + 1 = b.nextWire + 2; omega
    have hc_lt : cP.1 < cP.2.nextWire := by omega
    have hrest : ∀ x ∈ rest, x < cP.2.nextWire :=
      fun x hx => lt_trans (hacc x (List.mem_cons_of_mem a hx)) (by omega)
    obtain ⟨hwf3, hlen3, hnw3, hand3, hmem3⟩ := ih hwf2 hrest hc_lt
    refine ⟨hwf3, by simp [hlen3], by simp only [List.length_cons]; omega, ?_, ?_⟩
    · have hc2 : cP.2.revGates.countP MajGate.isAnd = b.revGates.countP MajGate.isAnd + 1 := by
        simp [cP, sP, CircBuilder.emitAnd, CircBuilder.emitXor, CircBuilder.emit,
          List.countP_cons, MajGate.isAnd]
      simp only [List.length_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hmr
      · omega
      · exact hmem3 x hmr

private theorem buildCount_spec {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    {acc : List ℕ} (hacc : ∀ a ∈ acc, a < b.nextWire) (n : ℕ) (hn : n ≤ b.nextWire) :
    let res := buildCount b acc n
    BuilderWF m res.2 ∧
      res.1.length = acc.length ∧
      res.2.nextWire = b.nextWire + 2 * n * acc.length ∧
      (res.2.revGates.countP MajGate.isAnd) =
        b.revGates.countP MajGate.isAnd + n * acc.length ∧
      (∀ x ∈ res.1, x < res.2.nextWire) := by
  induction n with
  | zero => exact ⟨hwf, rfl, by simp [buildCount], by simp [buildCount], hacc⟩
  | succ k ih =>
    dsimp only [buildCount]
    obtain ⟨hwf1, hlen1, hnw1, hand1, hmem1⟩ := ih (Nat.le_of_succ_le hn)
    have hk : k < (buildCount b acc k).2.nextWire := by omega
    obtain ⟨hwf2, hlen2, hnw2, hand2, hmem2⟩ := buildAddBit_spec hwf1 hmem1 hk
    refine ⟨hwf2, hlen2.trans hlen1, ?_, ?_, hmem2⟩
    · rw [hnw2, hnw1, hlen1]; ring
    · rw [hand2, hand1, hlen1]; ring

private theorem buildGeConst_spec {m : ℕ} {b : CircBuilder} (hwf : BuilderWF m b)
    (t pos : ℕ) {ge : ℕ} {acc : List ℕ}
    (hge : ge < b.nextWire) (hacc : ∀ a ∈ acc, a < b.nextWire) :
    let res := buildGeConst b t pos ge acc
    BuilderWF m res.2 ∧
      res.1 < res.2.nextWire ∧
      res.2.nextWire ≤ b.nextWire + 4 * acc.length ∧
      (res.2.revGates.countP MajGate.isAnd) =
        b.revGates.countP MajGate.isAnd + acc.length := by
  induction acc generalizing b pos ge with
  | nil => exact ⟨hwf, hge, by simp [buildGeConst], by simp [buildGeConst]⟩
  | cons a rest ih =>
    dsimp only [buildGeConst]
    have ha : a < b.nextWire := hacc a (List.mem_cons_self ..)
    cases hbit : t.testBit pos with
    | true =>
      simp only [↓reduceIte]
      set gP := b.emitAnd a ge
      have hwf1 : BuilderWF m gP.2 := builderWF_emitAnd hwf ha hge
      have hnw1 : gP.2.nextWire = b.nextWire + 1 := rfl
      have hge1 : gP.1 < gP.2.nextWire := by
        change b.nextWire < b.nextWire + 1
        omega
      have hrest1 : ∀ x ∈ rest, x < gP.2.nextWire := fun x hx =>
        lt_trans (hacc x (List.mem_cons_of_mem a hx)) (by omega)
      obtain ⟨hwf2, hlt2, hle2, hand2⟩ := ih hwf1 (pos + 1) hge1 hrest1
      have hc1 : gP.2.revGates.countP MajGate.isAnd = b.revGates.countP MajGate.isAnd + 1 := by
        simp [gP, CircBuilder.emitAnd, CircBuilder.emit, List.countP_cons, MajGate.isAnd]
      refine ⟨hwf2, hlt2, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      set naP := b.emitXor [a] true
      set ngP := naP.2.emitXor [ge] true
      set pP := ngP.2.emitAnd naP.1 ngP.1
      set geP := pP.2.emitXor [pP.1] true
      have hwf1 : BuilderWF m naP.2 := builderWF_emitXor hwf (by simpa using ha)
      have hwf2 : BuilderWF m ngP.2 := builderWF_emitXor hwf1 (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [hx]
        change ge < b.nextWire + 1
        omega)
      have hwf3 : BuilderWF m pP.2 := builderWF_emitAnd hwf2
        (by
          change b.nextWire < b.nextWire + 1 + 1
          omega)
        (by
          change b.nextWire + 1 < b.nextWire + 1 + 1
          omega)
      have hwf4 : BuilderWF m geP.2 := builderWF_emitXor hwf3 (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        change b.nextWire + 1 + 1 < b.nextWire + 1 + 1 + 1
        omega)
      have hnw4 : geP.2.nextWire = b.nextWire + 4 := by
        change b.nextWire + 1 + 1 + 1 + 1 = b.nextWire + 4
        omega
      have hge4 : geP.1 < geP.2.nextWire := by
        change b.nextWire + 1 + 1 + 1 < b.nextWire + 1 + 1 + 1 + 1
        omega
      have hrest4 : ∀ x ∈ rest, x < geP.2.nextWire := fun x hx =>
        lt_trans (hacc x (List.mem_cons_of_mem a hx)) (by omega)
      obtain ⟨hwf5, hlt5, hle5, hand5⟩ := ih hwf4 (pos + 1) hge4 hrest4
      have hc4 : geP.2.revGates.countP MajGate.isAnd = b.revGates.countP MajGate.isAnd + 1 := by
        simp [geP, pP, ngP, naP, CircBuilder.emitXor, CircBuilder.emitAnd, CircBuilder.emit,
          List.countP_cons, MajGate.isAnd]
      refine ⟨hwf5, hlt5, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

private theorem majCircuit_builder_spec (κ : ℕ) :
    let m := majWidth κ
    let w := majBitWidth κ
    let zP := CircBuilder.emitXor ⟨m, []⟩ [] false
    let cnt := buildCount zP.2 (List.replicate w zP.1) m
    let oP := cnt.2.emitXor [] true
    let res := buildGeConst oP.2 (majThreshold κ) 0 oP.1 cnt.1
    BuilderWF m res.2 ∧
      res.1 < res.2.nextWire ∧
      res.2.nextWire ≤ m + 2 + (2 * m + 4) * w ∧
      res.2.revGates.countP MajGate.isAnd = m * w + w := by
  dsimp only
  set m := majWidth κ
  set w := majBitWidth κ
  set zP := CircBuilder.emitXor ⟨m, []⟩ [] false
  set cnt := buildCount zP.2 (List.replicate w zP.1) m
  set oP := cnt.2.emitXor [] true
  have hwf1 : BuilderWF m zP.2 := builderWF_emitXor (builderWF_init m) (by simp)
  have hrep : ∀ a ∈ List.replicate w zP.1, a < zP.2.nextWire := fun a ha => by
    rw [List.mem_replicate] at ha
    change a < m + 1; rw [ha.2]; change m < m + 1; omega
  obtain ⟨hwf2, hlen2, hnw2, hand2, hmem2⟩ := buildCount_spec hwf1 hrep m
    (by change m ≤ m + 1; omega)
  have hwf3 : BuilderWF m oP.2 := builderWF_emitXor hwf2 (by simp)
  have hone3 : oP.1 < oP.2.nextWire := by change cnt.2.nextWire < cnt.2.nextWire + 1; omega
  have hmem3 : ∀ a ∈ cnt.1, a < oP.2.nextWire := fun a ha =>
    lt_trans (hmem2 a ha) (by change cnt.2.nextWire < cnt.2.nextWire + 1; omega)
  obtain ⟨hwf4, hlt4, hle4, hand4⟩ := buildGeConst_spec hwf3 (majThreshold κ) 0 hone3 hmem3
  have hz_nw : zP.2.nextWire = m + 1 := rfl
  have ho_nw : oP.2.nextWire = cnt.2.nextWire + 1 := rfl
  have hz_and : zP.2.revGates.countP MajGate.isAnd = 0 := by
    simp [zP, CircBuilder.emitXor, CircBuilder.emit, MajGate.isAnd]
  have ho_and : oP.2.revGates.countP MajGate.isAnd = cnt.2.revGates.countP MajGate.isAnd := by
    simp [oP, CircBuilder.emitXor, CircBuilder.emit, MajGate.isAnd]
  rw [List.length_replicate] at hlen2 hnw2 hand2
  refine ⟨hwf4, hlt4, ?_, ?_⟩
  · nlinarith
  · rw [hand4, ho_and, hand2, hz_and, hlen2, Nat.zero_add]

/-- Well-formedness of `majCircuit κ`: gate `g` writes wire `majWidth κ + g`, reads only strictly
earlier wires `< majWidth κ + g`, and `outWire < majWidth κ + gates.length`. -/
theorem majCircuit_wf (κ : ℕ) :
    (majCircuit κ).numInputs = majWidth κ ∧
    (∀ (g : ℕ) (hg : g < (majCircuit κ).gates.length),
      ((majCircuit κ).gates[g]'hg).dst = majWidth κ + g ∧
      ∀ x ∈ ((majCircuit κ).gates[g]'hg).inputs, x < majWidth κ + g) ∧
    (majCircuit κ).outWire < majWidth κ + (majCircuit κ).gates.length := by
  obtain ⟨hwf, hlt, _, _⟩ := majCircuit_builder_spec κ
  refine ⟨rfl, fun g hg => hwf.gate_ok g hg, ?_⟩
  have hlen : (majCircuit κ).gates.length =
      (buildGeConst _ (majThreshold κ) 0 _ _).2.revGates.length := List.length_reverse
  simpa only [majCircuit, List.length_reverse, hwf.len_eq] using hlt

/-- Exact `AND`-gate count of `majCircuit κ`: `majWidth κ * majBitWidth κ + majBitWidth κ`. -/
theorem majCircuit_andCount (κ : ℕ) :
    (majCircuit κ).gates.countP MajGate.isAnd =
      majWidth κ * majBitWidth κ + majBitWidth κ := by
  obtain ⟨_, _, _, hand⟩ := majCircuit_builder_spec κ
  simpa only [majCircuit, List.countP_reverse] using hand

/-- Explicit quadratic bound on `(majCircuit κ).gates.length`. -/
theorem majCircuit_gates_le (κ : ℕ) :
    (majCircuit κ).gates.length ≤ majCircuitMaxGates κ := by
  obtain ⟨hwf, _, hle, _⟩ := majCircuit_builder_spec κ
  have hw : majBitWidth κ ≤ majWidth κ + 1 := Nat.add_le_add_right (Nat.log2_le_self _) 1
  have hlen_eq := hwf.len_eq
  have hmul : (2 * majWidth κ + 4) * majBitWidth κ ≤ (2 * majWidth κ + 4) * (majWidth κ + 1) :=
    Nat.mul_le_mul_left _ hw
  dsimp only [majCircuit, majCircuitMaxGates]
  rw [List.length_reverse]
  omega

/-! ### Functional correctness and constraint soundness -/

/-- A wire assignment `w` satisfies gate `g` when `w g.dst = evalMajGate w g`. -/
@[expose] def gateHolds (w : ℕ → Bool) (g : MajGate) : Prop :=
  w g.dst = evalMajGate w g

private theorem evalMajGate_congr {w₁ w₂ : ℕ → Bool} {g : MajGate}
    (h : ∀ x ∈ g.inputs, w₁ x = w₂ x) : evalMajGate w₁ g = evalMajGate w₂ g := by
  cases g with
  | xor dst srcs c =>
    dsimp only [evalMajGate]
    congr 1
    have hfold : ∀ init, srcs.foldl (fun acc i => acc ^^ w₁ i) init =
        srcs.foldl (fun acc i => acc ^^ w₂ i) init := by
      induction srcs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
        exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) _
    exact hfold false
  | and dst a b =>
    simp only [evalMajGate, h a (by simp [MajGate.inputs]), h b (by simp [MajGate.inputs])]

private theorem evalGatesList_eq_of_lt {m : ℕ} {gs : List MajGate}
    (hwf : ∀ (i : ℕ) (hi : i < gs.length), (gs[i]'hi).dst = m + i)
    (w : ℕ → Bool) {x : ℕ} (hx : x < m) :
    evalGatesList w gs x = w x := by
  induction gs generalizing m w with
  | nil => rfl
  | cons g gs ih =>
    dsimp only [evalGatesList]
    have hdst : g.dst = m := by simpa using hwf 0 (Nat.zero_lt_succ _)
    have hwf' : ∀ (i : ℕ) (hi : i < gs.length), (gs[i]'hi).dst = (m + 1) + i := fun i hi => by
      have := hwf (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    rw [ih hwf' _ (Nat.lt_succ_of_lt hx), Function.update_of_ne (by omega)]

private theorem evalGatesList_eq_of_constraints_aux {m : ℕ} {gs : List MajGate}
    (hwf : ∀ (i : ℕ) (hi : i < gs.length),
      (gs[i]'hi).dst = m + i ∧ ∀ x ∈ (gs[i]'hi).inputs, x < m + i)
    {w w₀ : ℕ → Bool}
    (hin : ∀ x < m, w x = w₀ x)
    (hgs : ∀ (i : ℕ) (hi : i < gs.length), gateHolds w (gs[i]'hi)) :
    ∀ x < m + gs.length, w x = evalGatesList w₀ gs x := by
  induction gs generalizing m w₀ with
  | nil => intro x hx; simpa [evalGatesList] using hin x (by simpa using hx)
  | cons g gs ih =>
    have hg0 := hwf 0 (Nat.zero_lt_succ _)
    have hdst : g.dst = m := by simpa using hg0.1
    have hinputs : ∀ x ∈ g.inputs, x < m := by simpa using hg0.2
    have hwf' : ∀ (i : ℕ) (hi : i < gs.length),
        (gs[i]'hi).dst = (m + 1) + i ∧ ∀ x ∈ (gs[i]'hi).inputs, x < (m + 1) + i := fun i hi => by
      have := hwf (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
    have hgs' : ∀ (i : ℕ) (hi : i < gs.length), gateHolds w (gs[i]'hi) := fun i hi =>
      hgs (i + 1) (Nat.succ_lt_succ hi)
    have hin' : ∀ x < m + 1, w x = Function.update w₀ g.dst (evalMajGate w₀ g) x := by
      intro x hx
      by_cases ex : x = m
      · subst ex
        rw [← hdst, Function.update_self]
        have hh := hgs 0 (Nat.zero_lt_succ _)
        exact hh.trans (evalMajGate_congr fun y hy => hin y (hinputs y hy))
      · rw [Function.update_of_ne (by omega)]
        exact hin x (by omega)
    intro x hx
    dsimp only [evalGatesList]
    exact ih hwf' hin' hgs' x (by simp at hx; omega)

/-- **Constraint soundness:** any wire assignment `w : ℕ → Bool` agreeing with `zs` on input wires
`0 .. majWidth κ - 1` and satisfying every XOR and AND gate constraint of `majCircuit κ` forces
`w ((majCircuit κ).outWire) = evalMajCircuit κ zs`. -/
theorem wire_eq_evalWires_of_constraints {κ : ℕ} {zs w : ℕ → Bool}
    (hin : ∀ j < majWidth κ, w j = zs j)
    (hgs : ∀ (g : ℕ) (hg : g < (majCircuit κ).gates.length),
      gateHolds w ((majCircuit κ).gates[g]'hg)) :
    w (majCircuit κ).outWire = evalMajCircuit κ zs := by
  obtain ⟨_, hwf, hout⟩ := majCircuit_wf κ
  exact evalGatesList_eq_of_constraints_aux hwf hin hgs _ hout

/-- Little-endian natural value of a list of bit-wire indices under assignment `w`. -/
private def evalBits (w : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: rest => (if w a then 1 else 0) + 2 * evalBits w rest

/-- Wire assignment `w` satisfies every gate emitted into `b`. -/
private def BuilderHolds (b : CircBuilder) (w : ℕ → Bool) : Prop :=
  ∀ g ∈ b.revGates, gateHolds w g

private theorem evalMajWires_holds (κ : ℕ) (zs : ℕ → Bool) :
    ∀ (g : ℕ) (hg : g < (majCircuit κ).gates.length),
      gateHolds (evalMajWires (majCircuit κ) zs) ((majCircuit κ).gates[g]'hg) := by
  obtain ⟨_, hwf, _⟩ := majCircuit_wf κ
  have haux : ∀ (m : ℕ) (gs : List MajGate) (w₀ : ℕ → Bool),
      (∀ (i : ℕ) (hi : i < gs.length),
        (gs[i]'hi).dst = m + i ∧ ∀ x ∈ (gs[i]'hi).inputs, x < m + i) →
      ∀ (i : ℕ) (hi : i < gs.length), gateHolds (evalGatesList w₀ gs) (gs[i]'hi) := by
    intro m gs
    induction gs generalizing m with
    | nil => intro _ _ _ hi; simp at hi
    | cons g gs ih =>
      intro w₀ hwf i hi
      have hg0 := hwf 0 (Nat.zero_lt_succ _)
      have hdst : g.dst = m := by simpa using hg0.1
      have hinputs : ∀ x ∈ g.inputs, x < m := by simpa using hg0.2
      have hwf' : ∀ (j : ℕ) (hj : j < gs.length),
          (gs[j]'hj).dst = (m + 1) + j ∧ ∀ x ∈ (gs[j]'hj).inputs, x < (m + 1) + j := fun j hj => by
        have := hwf (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      cases i with
      | zero =>
        dsimp only [List.getElem_cons_zero, gateHolds, evalGatesList]
        have hkeep : ∀ x < m + 1, evalGatesList (Function.update w₀ g.dst (evalMajGate w₀ g)) gs x =
            Function.update w₀ g.dst (evalMajGate w₀ g) x := fun x hx =>
          evalGatesList_eq_of_lt (fun j hj => (hwf' j hj).1) _ hx
        rw [hkeep g.dst (by omega), Function.update_self]
        refine (evalMajGate_congr fun x hx => ?_).symm
        have hxlt : x < m := hinputs x hx
        rw [hkeep x (Nat.lt_succ_of_lt hxlt), Function.update_of_ne (by omega)]
      | succ j =>
        exact ih (m + 1) _ hwf' j (Nat.lt_of_succ_lt_succ hi)
  exact haux (majWidth κ) (majCircuit κ).gates zs hwf

private theorem evalMajWires_input (κ : ℕ) (zs : ℕ → Bool) {j : ℕ} (hj : j < majWidth κ) :
    evalMajWires (majCircuit κ) zs j = zs j := by
  obtain ⟨_, hwf, _⟩ := majCircuit_wf κ
  exact evalGatesList_eq_of_lt (fun i hi => (hwf i hi).1) zs hj

private theorem evalBits_replicate_zero (w : ℕ → Bool) {z : ℕ} (hz : w z = false) :
    ∀ k, evalBits w (List.replicate k z) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, evalBits, hz, evalBits_replicate_zero w hz k]

private theorem builderHolds_addBit {b : CircBuilder} {acc : List ℕ} {carry : ℕ} {w : ℕ → Bool}
    (hh : BuilderHolds (buildAddBit b acc carry).2 w) : BuilderHolds b w := by
  induction acc generalizing b carry with
  | nil => exact hh
  | cons a rest ih =>
    have h2 := ih hh
    intro g hg
    exact h2 g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))

private theorem builderHolds_count {b : CircBuilder} {acc : List ℕ} {n : ℕ} {w : ℕ → Bool}
    (hh : BuilderHolds (buildCount b acc n).2 w) : BuilderHolds b w := by
  induction n with
  | zero => exact hh
  | succ k ih => exact ih (builderHolds_addBit hh)

private theorem builderHolds_geConst {b : CircBuilder} {t pos ge : ℕ} {acc : List ℕ}
    {w : ℕ → Bool} (hh : BuilderHolds (buildGeConst b t pos ge acc).2 w) : BuilderHolds b w := by
  induction acc generalizing b pos ge with
  | nil => exact hh
  | cons a rest ih =>
    dsimp only [buildGeConst] at hh
    split_ifs at hh
    · intro g hg; exact ih hh g (List.mem_cons_of_mem _ hg)
    · intro g hg
      exact ih hh g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))))

private theorem buildAddBit_len (b : CircBuilder) (acc : List ℕ) (carry : ℕ) :
    (buildAddBit b acc carry).1.length = acc.length := by
  induction acc generalizing b carry with
  | nil => rfl
  | cons a rest ih => simp [buildAddBit, ih]

private theorem buildCount_len (b : CircBuilder) (acc : List ℕ) :
    ∀ n, (buildCount b acc n).1.length = acc.length
  | 0 => rfl
  | k + 1 => (buildAddBit_len _ _ _).trans (buildCount_len b acc k)

private theorem buildAddBit_eval {b : CircBuilder} {acc : List ℕ} {carry : ℕ} {w : ℕ → Bool}
    (hh : BuilderHolds (buildAddBit b acc carry).2 w)
    (hno : evalBits w acc + (if w carry then 1 else 0) < 2 ^ acc.length) :
    evalBits w (buildAddBit b acc carry).1 = evalBits w acc + (if w carry then 1 else 0) := by
  induction acc generalizing b carry with
  | nil =>
    simp only [evalBits, List.length_nil, pow_zero, zero_add] at hno ⊢
    have hc : w carry = false := by cases h : w carry <;> simp [h] at hno; rfl
    simp [buildAddBit, evalBits, hc]
  | cons a rest ih =>
    dsimp only [buildAddBit] at hh ⊢
    set b1 := (b.emitXor [a, carry] false).2
    set b2 := (b1.emitAnd a carry).2
    have hb2 : BuilderHolds b2 w := builderHolds_addBit hh
    have hc' : w (b1.emitAnd a carry).1 = (w a && w carry) := by
      have hg := hb2 (.and b1.nextWire a carry) (List.mem_cons_self ..)
      simpa [gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitAnd, CircBuilder.emit] using hg
    have hs : w (b.emitXor [a, carry] false).1 = (w a ^^ w carry) := by
      have hg := hb2 (.xor b.nextWire [a, carry] false)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simpa [gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit] using hg
    have hdiv : evalBits w rest + (if w (b1.emitAnd a carry).1 then 1 else 0) <
        2 ^ rest.length := by
      rw [hc']
      simp only [evalBits, List.length_cons, pow_succ'] at hno
      cases hwa : w a <;> cases hwc : w carry <;> simp [hwa, hwc] at hno ⊢ <;> omega
    have hrec := ih hh hdiv
    simp only [evalBits, hrec, hc', hs]
    cases w a <;> cases w carry <;> simp <;> omega

private theorem buildCount_eval {b : CircBuilder} {acc : List ℕ} {n : ℕ} {w : ℕ → Bool}
    (hh : BuilderHolds (buildCount b acc n).2 w)
    (hinit : evalBits w acc = 0) (hcap : n < 2 ^ acc.length) :
    evalBits w (buildCount b acc n).1 =
      ((Finset.range n).filter (fun j => w j = true)).card := by
  induction n with
  | zero => simpa [buildCount] using hinit
  | succ k ih =>
    dsimp only [buildCount] at hh ⊢
    have hcard := ih (builderHolds_addBit hh) (Nat.lt_of_succ_lt hcap)
    have hcard_le : ((Finset.range k).filter (fun j => w j = true)).card ≤ k :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hno : evalBits w (buildCount b acc k).1 + (if w k then 1 else 0) <
        2 ^ (buildCount b acc k).1.length := by
      rw [hcard, buildCount_len]
      cases w k <;> simp <;> omega
    rw [buildAddBit_eval hh hno, hcard, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hwk
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl

private theorem mod_two_pow_succ_eq (t pos : ℕ) :
    t % 2 ^ (pos + 1) = (if t.testBit pos then 2 ^ pos else 0) + t % 2 ^ pos := by
  have htb : (t / 2 ^ pos) % 2 = if t.testBit pos then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hmod : (t / 2 ^ pos) % 2 = 0 ∨ (t / 2 ^ pos) % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]
  have hdiv := Nat.div_add_mod t (2 ^ pos)
  have hdiv2 := Nat.div_add_mod (t / 2 ^ pos) 2
  have hlt : t % 2 ^ pos < 2 ^ pos := Nat.mod_lt t (Nat.two_pow_pos pos)
  have hdecomp : t = 2 ^ (pos + 1) * (t / 2 ^ pos / 2) +
      ((if t.testBit pos then 2 ^ pos else 0) + t % 2 ^ pos) := by
    rw [pow_succ']
    cases ht : t.testBit pos with
    | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_add] at htb ⊢
      calc t = 2 ^ pos * (t / 2 ^ pos) + t % 2 ^ pos := hdiv.symm
        _ = 2 ^ pos * (2 * (t / 2 ^ pos / 2) + (t / 2 ^ pos) % 2) + t % 2 ^ pos := by rw [hdiv2]
        _ = _ := by rw [htb]; ring
    | true =>
      simp only [ht, ↓reduceIte] at htb ⊢
      calc t = 2 ^ pos * (t / 2 ^ pos) + t % 2 ^ pos := hdiv.symm
        _ = 2 ^ pos * (2 * (t / 2 ^ pos / 2) + (t / 2 ^ pos) % 2) + t % 2 ^ pos := by rw [hdiv2]
        _ = _ := by rw [htb]; ring
  conv_lhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
  rw [pow_succ']
  cases t.testBit pos <;> simp <;> omega

private theorem buildGeConst_correct {b : CircBuilder} {t pos ge low : ℕ} {acc : List ℕ}
    {w : ℕ → Bool}
    (hh : BuilderHolds (buildGeConst b t pos ge acc).2 w)
    (hlow : low < 2 ^ pos)
    (hge : w ge = decide (t % 2 ^ pos ≤ low)) :
    w (buildGeConst b t pos ge acc).1 =
      decide (t % 2 ^ (pos + acc.length) ≤ low + 2 ^ pos * evalBits w acc) := by
  induction acc generalizing b pos ge low with
  | nil => simpa [buildGeConst, evalBits] using hge
  | cons a rest ih =>
    dsimp only [buildGeConst] at hh ⊢
    have hmod_step := mod_two_pow_succ_eq t pos
    have hlow' : low + 2 ^ pos * (if w a then 1 else 0) < 2 ^ (pos + 1) := by
      rw [pow_succ']; cases w a <;> simp <;> omega
    have hsum : low + 2 ^ pos * evalBits w (a :: rest) =
        (low + 2 ^ pos * (if w a then 1 else 0)) + 2 ^ (pos + 1) * evalBits w rest := by
      simp only [evalBits, pow_succ']; ring
    have hlen_eq : pos + (a :: rest).length = pos + 1 + rest.length := by
      simp only [List.length_cons]; omega
    rw [hlen_eq, hsum]
    have hlt : t % 2 ^ pos < 2 ^ pos := Nat.mod_lt t (Nat.two_pow_pos pos)
    cases hbit : t.testBit pos with
    | true =>
      simp only [hbit, ↓reduceIte] at hh ⊢
      have hb1 := builderHolds_geConst hh
      have hge1 : w (b.emitAnd a ge).1 = (w a && w ge) := by
        have hg := hb1 (.and b.nextWire a ge) (List.mem_cons_self ..)
        simpa [gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitAnd, CircBuilder.emit] using hg
      refine ih hh hlow' ?_
      rw [hge1, hge, hmod_step, hbit]
      cases w a <;> simp <;> omega
    | false =>
      simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hh ⊢
      set naP := b.emitXor [a] true
      set ngP := naP.2.emitXor [ge] true
      set pP := ngP.2.emitAnd naP.1 ngP.1
      set geP := pP.2.emitXor [pP.1] true
      have hb4 : BuilderHolds geP.2 w := builderHolds_geConst hh
      have hna : w naP.1 = !w a := by
        have hg := hb4 (.xor b.nextWire [a] true)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_self ..))))
        simpa [naP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit]
          using hg
      have hng : w ngP.1 = !w ge := by
        have hg := hb4 (.xor naP.2.nextWire [ge] true)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simpa [ngP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit]
          using hg
      have hp : w pP.1 = (!w a && !w ge) := by
        have hg := hb4 (.and ngP.2.nextWire naP.1 ngP.1)
          (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simpa [pP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitAnd, CircBuilder.emit,
          hna, hng] using hg
      have hge4 : w geP.1 = (w a || w ge) := by
        have hg := hb4 (.xor pP.2.nextWire [pP.1] true) (List.mem_cons_self ..)
        have h1 : w geP.1 = !(!w a && !w ge) := by
          simpa [geP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit,
            hp] using hg
        rw [h1]; cases w a <;> cases w ge <;> rfl
      refine ih hh hlow' ?_
      rw [hge4, hge, hmod_step, hbit]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      cases w a with
      | false => simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      | true =>
        simp only [Bool.true_or, ↓reduceIte, mul_one]
        exact (decide_eq_true (by omega)).symm

/-- Exact characterization of `evalMajCircuit κ zs`: outputs `true` iff at least `3 * κ + 1` of the
`6 * κ + 1` inputs `zs 0, ..., zs (6 * κ)` equal `true`. -/
theorem evalMajCircuit_eq_decide (κ : ℕ) (zs : ℕ → Bool) :
    evalMajCircuit κ zs =
      decide (majThreshold κ ≤
        ((Finset.range (majWidth κ)).filter (fun j => zs j = true)).card) := by
  set w := evalMajWires (majCircuit κ) zs
  set zP := CircBuilder.emitXor ⟨majWidth κ, []⟩ [] false
  set cnt := buildCount zP.2 (List.replicate (majBitWidth κ) zP.1) (majWidth κ)
  set oP := cnt.2.emitXor [] true
  have hholds : BuilderHolds (buildGeConst oP.2 (majThreshold κ) 0 oP.1 cnt.1).2 w := by
    intro g hg
    have hmem : g ∈ (majCircuit κ).gates := by
      dsimp only [majCircuit]; exact List.mem_reverse.mpr hg
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact evalMajWires_holds κ zs idx hidx
  have hb3 : BuilderHolds oP.2 w := builderHolds_geConst hholds
  have hone : w oP.1 = true := by
    have hg := hb3 (.xor cnt.2.nextWire [] true) (List.mem_cons_self ..)
    simpa [oP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit] using hg
  have hb2 : BuilderHolds cnt.2 w := fun g hg => hb3 g (List.mem_cons_of_mem _ hg)
  have hb1 : BuilderHolds zP.2 w := builderHolds_count hb2
  have hzero : w zP.1 = false := by
    have hg := hb1 (.xor (majWidth κ) [] false) (List.mem_cons_self ..)
    simpa [zP, gateHolds, evalMajGate, MajGate.dst, CircBuilder.emitXor, CircBuilder.emit] using hg
  have h2pow : majWidth κ < 2 ^ majBitWidth κ := by
    rw [majBitWidth, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (majWidth κ)
  have hcap : majWidth κ < 2 ^ (List.replicate (majBitWidth κ) zP.1).length := by
    rw [List.length_replicate]; exact h2pow
  have hcnt : evalBits w cnt.1 =
      ((Finset.range (majWidth κ)).filter (fun j => w j = true)).card :=
    buildCount_eval hb2 (evalBits_replicate_zero w hzero _) hcap
  have hge0 : w oP.1 = decide (majThreshold κ % 2 ^ 0 ≤ 0) := by
    rw [hone, pow_zero, Nat.mod_one]; rfl
  have hge := buildGeConst_correct hholds (low := 0) (by norm_num) hge0
  have hlen : cnt.1.length = majBitWidth κ := by
    simpa [cnt] using buildCount_len zP.2 (List.replicate (majBitWidth κ) zP.1) (majWidth κ)
  have htlt : majThreshold κ < 2 ^ majBitWidth κ :=
    lt_of_le_of_lt (show 3 * κ + 1 ≤ 6 * κ + 1 by omega) h2pow
  have hfilt : (Finset.range (majWidth κ)).filter (fun j => w j = true) =
      (Finset.range (majWidth κ)).filter (fun j => zs j = true) := by
    refine Finset.filter_congr fun j hj => ?_
    change evalMajWires (majCircuit κ) zs j = true ↔ zs j = true
    rw [evalMajWires_input κ zs (Finset.mem_range.mp hj)]
  change w (buildGeConst oP.2 (majThreshold κ) 0 oP.1 cnt.1).1 = _
  rw [hge, hcnt, hlen, hfilt, zero_add, pow_zero, one_mul, zero_add, Nat.mod_eq_of_lt htlt]

/-- The majority circuit `majCircuit κ` has strictly positive gate count. -/
theorem majCircuit_gates_pos (κ : ℕ) : 0 < (majCircuit κ).gates.length := by
  have h1 : 0 < (majCircuit κ).gates.countP MajGate.isAnd := by
    rw [majCircuit_andCount]; unfold majWidth majBitWidth; positivity
  exact lt_of_lt_of_le h1 List.countP_le_length

/-- If at least `majThreshold κ = 3 * κ + 1` of the `majWidth κ = 6 * κ + 1` inputs equal `b`,
then `evalMajCircuit κ zs = b`. -/
theorem evalMajCircuit_eq_of_majority {κ : ℕ} {zs : ℕ → Bool} {b : Bool}
    (hmaj : majThreshold κ ≤ ((Finset.range (majWidth κ)).filter (fun j => zs j = b)).card) :
    evalMajCircuit κ zs = b := by
  rw [evalMajCircuit_eq_decide]
  cases b with
  | true => exact decide_eq_true hmaj
  | false =>
    rw [decide_eq_false_iff_not, not_le]
    have hdisj : Disjoint
        ((Finset.range (majWidth κ)).filter (fun j => zs j = true))
        ((Finset.range (majWidth κ)).filter (fun j => zs j = false)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hsub1 : (Finset.range (majWidth κ)).filter (fun j => zs j = true) ⊆
        Finset.range (majWidth κ) := Finset.filter_subset _ _
    have hsub2 : (Finset.range (majWidth κ)).filter (fun j => zs j = false) ⊆
        Finset.range (majWidth κ) := Finset.filter_subset _ _
    have hcard : (Finset.range (majWidth κ)).card = majWidth κ := Finset.card_range _
    finset_card [majWidth, majThreshold]

/-! ### Elementary product security bounds -/

/-- Elementary privacy union bound: `(6 * κ + 1) * 2^{-(2 * κ + 4)} ≤ 2^{-κ}` for every `κ`. -/
theorem privacy_product_bound (κ : ℕ) :
    ((majWidth κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0)⁻¹) ^ (privRep κ) ≤ (2 : ℝ≥0)⁻¹ ^ κ := by
  have hnat : 6 * κ + 1 ≤ 2 ^ (κ + 4) := by
    induction κ with
    | zero => decide
    | succ k ih =>
      rw [Nat.succ_add, Nat.pow_succ]
      have hpos : 16 ≤ 2 ^ (k + 4) := by
        have : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
  have hcast : ((6 * κ + 1 : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ (κ + 4) := by exact_mod_cast hnat
  have hsplit : privRep κ = κ + (κ + 4) := by unfold privRep; omega
  rw [hsplit, pow_add, ← mul_assoc, inv_pow, inv_pow]
  calc ((majWidth κ : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ κ)⁻¹ * ((2 : ℝ≥0) ^ (κ + 4))⁻¹
      = ((6 * κ + 1 : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (κ + 4))⁻¹ * ((2 : ℝ≥0) ^ κ)⁻¹ := by ring
    _ ≤ (2 : ℝ≥0) ^ (κ + 4) * ((2 : ℝ≥0) ^ (κ + 4))⁻¹ * ((2 : ℝ≥0) ^ κ)⁻¹ := by gcongr
    _ = ((2 : ℝ≥0) ^ κ)⁻¹ := by rw [mul_inv_cancel₀ (by positivity), one_mul]

/-- Elementary soundness product bound: `(3 / 4) ^ (3 * κ + 1) ≤ 2^{-κ}` for every `κ`. -/
theorem soundness_product_bound (κ : ℕ) :
    ((3 : ℝ≥0) / 4) ^ (majThreshold κ) ≤ (2 : ℝ≥0)⁻¹ ^ κ := by
  have hnat : 3 ^ (3 * κ + 1) ≤ 2 ^ (5 * κ + 2) := by
    have h1 : 3 ^ (3 * κ + 1) = 3 * 27 ^ κ := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    have h2 : 2 ^ (5 * κ + 2) = 4 * 32 ^ κ := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [h1, h2]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) κ)
  have hcast : (3 : ℝ≥0) ^ (3 * κ + 1) ≤ (2 : ℝ≥0) ^ (5 * κ + 2) := by exact_mod_cast hnat
  rw [div_pow, inv_pow]
  have h4 : (4 : ℝ≥0) ^ (3 * κ + 1) = (2 : ℝ≥0) ^ (6 * κ + 2) := by
    have : (4 : ℝ≥0) = 2 ^ 2 := by norm_num
    rw [this, ← pow_mul]
    congr 1
    omega
  have hpow : (2 : ℝ≥0) ^ (6 * κ + 2) = (2 : ℝ≥0) ^ (5 * κ + 2) * (2 : ℝ≥0) ^ κ := by
    rw [← pow_add]
    congr 1
    omega
  rw [h4, hpow, div_le_iff₀ (by positivity)]
  calc (3 : ℝ≥0) ^ (3 * κ + 1)
      ≤ (2 : ℝ≥0) ^ (5 * κ + 2) := hcast
    _ = ((2 : ℝ≥0) ^ κ)⁻¹ * ((2 : ℝ≥0) ^ (5 * κ + 2) * (2 : ℝ≥0) ^ κ) := by
        rw [mul_comm ((2 : ℝ≥0) ^ (5 * κ + 2)), ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]

end Cslib.Crypto.Protocols.UC
