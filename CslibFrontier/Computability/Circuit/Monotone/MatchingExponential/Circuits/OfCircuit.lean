/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Basic
import CslibFrontier.Computability.Circuit.Program

/-!
# Library circuits as gate graphs

The lifting argument of the note walks through a monotone circuit given as a graph of gates
(`MonotoneMatching.MonotoneCircuit`). Every circuit of the library over the monotone basis
`Cslib.Circuits.Monotone.signature` gives such a graph, with one node for each input and each
gate. A node fires on a set of variables exactly when its wire carries `true` on the indicator
of that set, so the graph accepts what the circuit computes.

## Main definitions

* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.ofCircuit`: the gate graph of a library
  circuit whose input `i` reads the variable `var i`.

## Main results

* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.fires_ofCircuit`: a node fires exactly when
  its wire carries `true`.
* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.accepts_ofCircuit`: the graph accepts a set
  exactly when the circuit outputs `true` on its indicator.
* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.size_ofCircuit`: the graph has one node for
  each input and each gate.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open Cslib.Circuits

variable {ι : Type} {m s : ℕ}

/-- The node of a wire: the inputs come first, then the gates. -/
def wireNode : Wire m s → Fin (m + s)
  | .input i => Fin.castAdd s i
  | .gate k => Fin.natAdd m k

/-- The wire of a node, inverse to `wireNode`. -/
def nodeWire : Fin (m + s) → Wire m s :=
  Fin.addCases Wire.input Wire.gate

@[simp] theorem nodeWire_wireNode (w : Wire m s) : nodeWire (wireNode w) = w := by
  cases w <;> simp [nodeWire, wireNode]

@[simp] theorem wireNode_nodeWire (p : Fin (m + s)) : wireNode (nodeWire p) = p := by
  induction p using Fin.addCases <;> simp [nodeWire, wireNode]

/-- The node of a line: AND and OR of the nodes of its wires, and the constants as the empty
conjunction (true) and the empty disjunction (false). -/
def lineGate (l : Line Monotone.signature m s) : Gate ι (Fin (m + s)) :=
  match l with
  | ⟨.const true, _⟩ => .and ∅
  | ⟨.const false, _⟩ => .or ∅
  | ⟨.and, w⟩ => .and (Set.range fun j => wireNode (w j))
  | ⟨.or, w⟩ => .or (Set.range fun j => wireNode (w j))

/-- The children of a line's node are the nodes of its wires. -/
theorem mem_children_lineGate {l : Line Monotone.signature m s} {p : Fin (m + s)}
    (h : p ∈ (lineGate l : Gate ι (Fin (m + s))).children) : ∃ j, wireNode (l.wires j) = p := by
  rcases l with ⟨(_ | _) | _ | _, w⟩ <;> simp_all [lineGate, Gate.children]

/-- A line's node fires, given the values of the nodes it reads, exactly when the line computes
`true` from the corresponding wire values. -/
theorem lineGate_iff (l : Line Monotone.signature m s) (P : Fin (m + s) → Prop)
    (v : Wire m s → Bool) (hP : ∀ w, P (wireNode w) ↔ v w = true) :
    (match (lineGate l : Gate ι (Fin (m + s))) with
      | .input _ => False
      | .and c => ∀ p ∈ c, P p
      | .or c => ∃ p ∈ c, P p) ↔
      Monotone.interpretation l.op (v ∘ l.wires) = true := by
  rcases l with ⟨(_ | _) | _ | _, w⟩
  · simp [lineGate]
  · simp [lineGate]
  · simp only [lineGate, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, hP,
      Monotone.interpretation_and, Function.comp_apply, Bool.and_eq_true]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  · simp only [lineGate, Set.mem_range, exists_exists_eq_and, hP, Monotone.interpretation_or,
      Function.comp_apply, Bool.or_eq_true]
    exact ⟨fun ⟨j, hj⟩ => by fin_cases j; exacts [.inl hj, .inr hj],
      fun h => h.elim (fun h0 => ⟨0, h0⟩) fun h1 => ⟨1, h1⟩⟩

namespace MonotoneCircuit

/-- The gate graph of a library circuit whose input `i` reads the variable `var i`. Its nodes are
the inputs followed by the gates, and its output is the node of the output wire. -/
def ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) : MonotoneCircuit ι where
  size := m + C.size
  gate := Fin.addCases (fun i => .input (var i)) fun k => lineGate (C.program.lines k)
  acyclic g := by
    induction g using Fin.addCases with
    | left i => simp [Gate.children]
    | right k =>
      intro p hp
      rw [Fin.addCases_right] at hp
      obtain ⟨j, rfl⟩ := mem_children_lineGate hp
      cases hw : (C.program.lines k).wires j with
      | input i => exact Fin.lt_def.2 (by simp [wireNode]; omega)
      | gate j' =>
        have := C.program.lt_of_lines_wires_eq_gate k j j' hw
        exact Fin.lt_def.2 (by simp [wireNode]; omega)
  output := wireNode (C.outputs 0)

/-- The gate graph has one node for each input and each gate. -/
@[simp] theorem size_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) :
    (ofCircuit C var).size = m + C.size := rfl

/-- A node of the gate graph fires exactly when its wire carries `true`. -/
theorem fires_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) (X : Set ι)
    [DecidablePred (· ∈ X)] (w : Wire m C.size) :
    (ofCircuit C var).Fires X (wireNode w) ↔
      C.program.trace Monotone.interpretation (fun i => decide (var i ∈ X)) w = true := by
  set x : Fin m → Bool := fun i => decide (var i ∈ X)
  suffices ∀ p, (ofCircuit C var).Fires X p ↔
      C.program.trace Monotone.interpretation x (nodeWire p) = true by
    simpa using this (wireNode w)
  intro p
  induction p using (ofCircuit C var).gate_induction with
  | input g i h =>
    rw [fires_input h]
    induction g using Fin.addCases with
    | left i' =>
      simp only [ofCircuit, Fin.addCases_left, Gate.input.injEq] at h
      simp [nodeWire, x, h]
    | right k =>
      exfalso
      simp only [ofCircuit, Fin.addCases_right] at h
      rcases hl : C.program.lines k with ⟨(_ | _) | _ | _, w⟩ <;> simp [hl, lineGate] at h
  | and g c h ih =>
    rw [fires_and h]
    induction g using Fin.addCases with
    | left i' => simp [ofCircuit] at h
    | right k =>
      have key := lineGate_iff (ι := ι) (C.program.lines k)
        (fun p => C.program.trace Monotone.interpretation x (nodeWire p) = true)
        (C.program.trace Monotone.interpretation x) (by simp)
      simp only [ofCircuit, Fin.addCases_right] at h
      rw [h] at key
      simp only at key
      refine (forall₂_congr ih).trans (key.trans ?_)
      simp only [nodeWire, Fin.addCases_right, Program.trace_gateWire, Program.gateFunction]
      rw [← Program.lines_eval]
      rfl
  | or g c h ih =>
    rw [fires_or h]
    induction g using Fin.addCases with
    | left i' => simp [ofCircuit] at h
    | right k =>
      have key := lineGate_iff (ι := ι) (C.program.lines k)
        (fun p => C.program.trace Monotone.interpretation x (nodeWire p) = true)
        (C.program.trace Monotone.interpretation x) (by simp)
      simp only [ofCircuit, Fin.addCases_right] at h
      rw [h] at key
      simp only at key
      refine (exists_congr fun g' => and_congr_right fun hg' => ih g' hg').trans (key.trans ?_)
      simp only [nodeWire, Fin.addCases_right, Program.trace_gateWire, Program.gateFunction]
      rw [← Program.lines_eval]
      rfl

/-- The gate graph accepts a set of variables exactly when the circuit outputs `true` on the
indicator of that set. -/
theorem accepts_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) (X : Set ι)
    [DecidablePred (· ∈ X)] :
    (ofCircuit C var).Accepts X ↔
      C.eval Monotone.interpretation (fun i => decide (var i ∈ X)) 0 = true :=
  fires_ofCircuit C var X (C.outputs 0)

end MonotoneCircuit

end MonotoneMatching

end Cslib.CryptoNotes
