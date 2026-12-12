/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege

/-!
# Extension-Free DAG Circuit Frege (`CF`)

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`) core definitions of extension-free DAG Circuit Frege (`CF`)
[Krajicek1995, Jerabek2004] over `{⊥, ∧, ∨, →}`.

## Main definitions

* `Cslib.Logic.PL.CF.PropGate`: gate of an acyclic propositional formula circuit.
* `Cslib.Logic.PL.CF.PropCircuit`: acyclic propositional formula DAG.
* `Cslib.Logic.PL.CF.PropCircuit.gateCount`: total number of gates in a propositional circuit.
* `Cslib.Logic.PL.CF.PropCircuit.wireFormula`: syntactic formula unfolding of a circuit wire.
* `Cslib.Logic.PL.CF.PropCircuit.toFormula`: output formula represented by a propositional circuit.
* `Cslib.Logic.PL.CF.dagSize`: total DAG gate count across a Circuit Frege derivation.
* `Cslib.Logic.PL.CF.IsProof`: extension-free DAG Circuit Frege derivations.
* `Cslib.Logic.PL.CF.RefutableInSize`: DAG-size-bounded Circuit Frege refutability.

## References

* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.5][Krajicek1995]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

namespace CF

/-- Gate of an acyclic propositional formula circuit over `{⊥, ∧, ∨, →}` at wire index `k`. -/
inductive PropGate (V : Type*) (k : ℕ) where
  /-- Constant falsity gate `⊥`. -/
  | falsum : PropGate V k
  /-- Input atom gate `v : V`. -/
  | atom (v : V) : PropGate V k
  /-- Conjunction gate over earlier wires `i, j : Fin k`. -/
  | and (i j : Fin k) : PropGate V k
  /-- Disjunction gate over earlier wires `i, j : Fin k`. -/
  | or (i j : Fin k) : PropGate V k
  /-- Implication gate over earlier wires `i, j : Fin k`. -/
  | imp (i j : Fin k) : PropGate V k

/-- Acyclic propositional formula DAG with `lastIdx + 1` gates evaluated at `Fin.last lastIdx`. -/
structure PropCircuit (V : Type*) where
  /-- Index of the output gate (`gateCount = lastIdx + 1`). -/
  lastIdx : ℕ
  /-- Topological gate assignment at each wire `k : Fin (lastIdx + 1)`. -/
  gate : (k : Fin (lastIdx + 1)) → PropGate V k.val

/-- Total number of gates in `C : PropCircuit V`. -/
@[expose] def PropCircuit.gateCount (C : PropCircuit V) : ℕ := C.lastIdx + 1

/-- Syntactic formula unfolding of wire `k` of `C`. -/
@[expose] def PropCircuit.wireFormula (C : PropCircuit V) (k : Fin (C.lastIdx + 1)) :
    Frege.Formula V :=
  match C.gate k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Output formula represented by `C : PropCircuit V`. -/
@[expose] def PropCircuit.toFormula (C : PropCircuit V) : Frege.Formula V :=
  C.wireFormula (Fin.last C.lastIdx)

/-- Total DAG gate count across a `Circuit Frege` derivation. -/
@[expose] def dagSize (cs : List (PropCircuit V)) : ℕ :=
  (cs.map PropCircuit.gateCount).sum

/-- Extension-free `Circuit Frege` derivations from `Γ` over unextended variables `V`. -/
inductive IsProof (Γ : List (Frege.Formula V)) : List (PropCircuit V) → Prop where
  /-- Empty derivation. -/
  | nil : IsProof Γ []
  /-- Introduce a circuit unfolding to a hypothesis in `Γ`. -/
  | hyp {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : C.toFormula ∈ Γ) : IsProof Γ (C :: cs)
  /-- Introduce a circuit unfolding to an instance of `Frege.IsAxiom`. -/
  | ax {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : Frege.IsAxiom C.toFormula) : IsProof Γ (C :: cs)
  /-- Modus ponens from earlier circuits `A` and `B` with `B.toFormula = (A → C)`. -/
  | mp {cs : List (PropCircuit V)} {A B C : PropCircuit V}
      (h : IsProof Γ cs) (hA : A ∈ cs) (hB : B ∈ cs)
      (himp : B.toFormula = Frege.Formula.imp A.toFormula C.toFormula) :
      IsProof Γ (C :: cs)

/-- `Γ` has a `Circuit Frege` refutation of total DAG gate size at most `s`. -/
@[expose] def RefutableInSize (Γ : List (Frege.Formula V)) (s : ℕ) : Prop :=
  ∃ cs : List (PropCircuit V),
    IsProof Γ cs ∧ (∃ C ∈ cs, C.toFormula = ⊥) ∧ dagSize cs ≤ s

end CF

end Cslib.Logic.PL
