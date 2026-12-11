/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Program
public import CslibFrontier.Computability.Circuit.Simulation
public import Mathlib.Data.Finset.Card

/-!
# Counting gates matching an operation predicate

Generic gate-set and gate-count helpers for straight-line `Program`s and `Circuit`s filtered by an
operation predicate `p : σ.Op → Bool`:

* `Cslib.Circuits.Program.opGateSet`: finset of gate indices matching `p`.
* `Cslib.Circuits.Program.opGates`: number of gates matching `p` in a program.
* `Cslib.Circuits.Circuit.opGates`: number of gates matching `p` in a circuit.
* `Cslib.Circuits.Program.opGates_eq_cost`: bridge to weighted program cost `Program.cost`.
* `Cslib.Circuits.Program.opGateSet_gate`, `Cslib.Circuits.Program.opGates_gate`: gate-set and
  gate-count recurrence under appending a line.
* `Cslib.Circuits.Program.opGates_add_le_of_disjoint`: disjoint predicates sum to at most `g`.
* `Cslib.Circuits.Circuit.opGates_le_size`, `Cslib.Circuits.Circuit.opGates_mapInputs`: size bound
  and invariance under input relabeling.
-/

public section

namespace Cslib.Circuits

universe v

variable {σ : Signature.{v}}

/-- Indices of gates in `P` whose operation satisfies predicate `p`. -/
@[expose] def Program.opGateSet (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g) : Finset (Fin g) :=
  Finset.univ.filter fun j => p (P.lines j).op = true

/-- An empty program has no gates matching any operation predicate. -/
@[simp] theorem Program.opGateSet_empty (p : σ.Op → Bool) {n : ℕ} :
    (Program.empty : Program σ n 0).opGateSet p = ∅ := rfl

/-- Number of gates in `P` whose operation satisfies predicate `p`. -/
@[expose] def Program.opGates (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g) : ℕ :=
  (P.opGateSet p).card

/-- Number of gates in `C` whose operation satisfies predicate `p`. -/
@[expose] def Circuit.opGates (p : σ.Op → Bool) {n o : ℕ} (C : Circuit σ n o) : ℕ :=
  C.program.opGates p

/-- Membership in `P.opGateSet p` holds precisely when gate `j`'s operation satisfies `p`. -/
theorem Program.mem_opGateSet_iff (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g) (j : Fin g) :
    j ∈ P.opGateSet p ↔ p (P.lines j).op = true := by
  simp only [Program.opGateSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Counting gates matching `p` coincides with the `{0, 1}`-weighted `Program.cost`. -/
theorem Program.opGates_eq_cost (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g) :
    P.opGates p = P.cost (fun op => if p op then 1 else 0) := by
  rw [Program.opGates, Program.opGateSet, Program.cost_eq_sum, Finset.card_filter]

/-- The number of gates matching `p` in `P` is at most the total gate count `g`. -/
theorem Program.opGates_le_size (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g) :
    P.opGates p ≤ g :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin g)

/-- The number of gates matching `p` in `C` is at most `C.size`. -/
theorem Circuit.opGates_le_size (p : σ.Op → Bool) {n o : ℕ} (C : Circuit σ n o) :
    C.opGates p ≤ C.size :=
  C.program.opGates_le_size p

/-- Disjoint operation predicates count to at most the total number of gates `g`. -/
theorem Program.opGates_add_le_of_disjoint {p q : σ.Op → Bool}
    (hpq : ∀ op, p op = true → q op = true → False) {n g : ℕ} (P : Program σ n g) :
    P.opGates p + P.opGates q ≤ g := by
  have hdisj : Disjoint (P.opGateSet p) (P.opGateSet q) :=
    Finset.disjoint_left.mpr fun j hp hq =>
      hpq (P.lines j).op ((P.mem_opGateSet_iff p j).mp hp) ((P.mem_opGateSet_iff q j).mp hq)
  calc P.opGates p + P.opGates q
      = (P.opGateSet p ∪ P.opGateSet q).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_le_univ _
    _ = g := Fintype.card_fin g

/-- Relabeling inputs preserves the operation of every gate line in `P`. -/
theorem Program.lines_mapInputs_op {n n' g : ℕ} (P : Program σ n g) (f : Fin n → Fin n')
    (j : Fin g) : ((P.mapInputs f).lines j).op = (P.lines j).op := by
  induction P with
  | empty => exact j.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Program.mapInputs_gate, Program.lines_gate_last, Line.mapWires_op]; rfl
    · simp only [Program.mapInputs_gate, Program.lines_gate_castSucc, Line.mapWires_op, ih k]

/-- Relabeling inputs does not change `C.opGates p`. -/
theorem Circuit.opGates_mapInputs (p : σ.Op → Bool) {n n' o : ℕ} (f : Fin n → Fin n')
    (C : Circuit σ n o) : (C.mapInputs f).opGates p = C.opGates p := by
  unfold Circuit.opGates Program.opGates Program.opGateSet
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Circuit.mapInputs_program,
    Program.lines_mapInputs_op]

/-- Appending a gate line shifts existing matching indices by `Fin.castSucc` and inserts
`Fin.last g` iff `p line.op = true`. -/
theorem Program.opGateSet_gate (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g)
    (line : Line σ n g) :
    (P.gate line).opGateSet p =
      (P.opGateSet p).image Fin.castSucc ∪
        (if p line.op = true then {Fin.last g} else ∅) := by
  ext j
  simp only [Program.mem_opGateSet_iff, Finset.mem_union, Finset.mem_image]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Program.lines_gate_last, Line.mapWires_op]
    constructor
    · intro h; right; simp [h]
    · rintro (⟨k, _, hk⟩ | h)
      · exact absurd (congrArg Fin.val hk) (by simp; omega)
      · split_ifs at h with hop
        · exact hop
        · exact absurd h (Finset.notMem_empty _)
  · simp only [Program.lines_gate_castSucc]
    constructor
    · intro h; left; exact ⟨k, h, rfl⟩
    · rintro (⟨k', hk', heq⟩ | h)
      · have := Fin.castSucc_injective g heq; rwa [← this]
      · split_ifs at h
        · exact absurd (congrArg Fin.val (Finset.mem_singleton.mp h)) (by simp; omega)
        · exact absurd h (Finset.notMem_empty _)

/-- Appending a gate line increments `P.opGates p` by `1` iff `p line.op = true`. -/
theorem Program.opGates_gate (p : σ.Op → Bool) {n g : ℕ} (P : Program σ n g)
    (line : Line σ n g) :
    (P.gate line).opGates p = P.opGates p + (if p line.op = true then 1 else 0) := by
  rw [Program.opGates_eq_cost, Program.opGates_eq_cost, Program.cost_gate]

end Cslib.Circuits
