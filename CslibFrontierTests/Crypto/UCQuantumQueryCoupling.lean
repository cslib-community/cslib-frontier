/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# Tests for coupled oracle handlers

A closed oracle machine with no register and two ports. Its state is a table
`{0,1}⁴ → {0,1}¹` and a flag.

* The coherent port `true` lends five wires, four address wires and one answer wire. It applies the
  gate `xorGate` of the table to them.
* The refresh port `false` lends nothing, overwrites the table with the zero table and sets the
  flag.

With the nonce `n : Fin 4 → Bool`, side A flips one table entry. Side B starts from
the zero table, both with the flag clear. The handlers are coupled along "the states are the
initial ones" (`handlerCoupled`): a coherent query is one coupled query of energy `2` (the
changes lie on disjoint points), after which the states are unchanged; a refresh makes the states
equal. A program making one coherent query and measuring the response wire then gives runs whose
gates differ in at most one query (`gatesDifferUntil`), and the two worlds that draw the nonce
uniformly are within `1/2` (`abs_sub_run_le`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumQueryCoupling

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

/-- A four-bit-address table. -/
abbrev Table : Type := (Fin 4 → Bool) → Fin 1 → Bool

/-- The wires lent by each port: five for the coherent query, none for the refresh. -/
abbrev lend : Bool → Type
  | true => Fin 5
  | false => Empty

/-- The oracle's state: the table and the refresh flag. -/
abbrev OState : Type := Table × Bool

/-- The zero table. -/
def zeroTable : Table := fun _ _ => false

/-- Side A's table: the zero table changed at the point `n`. -/
def tableA (n : Fin 4 → Bool) : Table := Function.update zeroTable n fun _ => true

/-- The oracle: the coherent port applies the XOR gate of the table to the five lent wires; the
refresh port overwrites the table and sets the flag. -/
noncomputable def oracle :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit where
  State := OState
  init := pure (zeroTable, false)
  handle
    | true => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin 5))
          (.inl ⟨4 + 1, Function.Embedding.inr, .unitary (xorGate s.1)⟩)
        return ((), s)
    | false => fun _ => pure ((), (zeroTable, true))

/-- Side A starts from the changed table. -/
def sA (n : Fin 4 → Bool) : oracle.State := (tableA n, false)

/-- Side B starts from the zero table, for every `n`. -/
def sB (_n : Fin 4 → Bool) : oracle.State := (zeroTable, false)

/-- The untriggered phase: the states are the initial ones. -/
def R (a b : (Fin 4 → Bool) → oracle.State) : Prop := a = sA ∧ b = sB

/-- A coherent query costs one query; a refresh costs none. -/
def cost (q : Bool) : ℕ := if q then 1 else 0

/-- **The energy of the table changes**: they lie on the disjoint points `point n`. -/
theorem energy :
    SumSqBound (fun n => (xorGate (tableA n) : Matrix (Fin (4 + 1) → Bool) (Fin (4 + 1) → Bool) ℂ) -
      (xorGate zeroTable : Matrix (Fin (4 + 1) → Bool) (Fin (4 + 1) → Bool) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le zeroTable tableA (fun n => {n})
    (fun _ _ hnm => Set.disjoint_singleton.mpr fun h => hnm h)
    (fun _ _ hx => Function.update_of_ne hx _ _)

/-- **The handlers are coupled**: a coherent query is one coupled query after which the states are
unchanged, and a refresh makes the states equal. -/
theorem handlerCoupled : oracle.HandlerCoupled 2 R cost := by
  rintro (_ | _) a b ⟨rfl, rfl⟩
  · exact .done (fun _ => rfl) (HandlerCoupled.post_refl _)
  · exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (tableA n)) (xorGate zeroTable)
      (fun n _ => pure ((), sA n)) (fun n _ => pure ((), sB n)) energy
      (.ret (fun n => ((), sA n)) (fun n => ((), sB n))
        (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩))

/-- The response wire of the program's register. -/
def responseWire : Fin 1 ↪ Fin 5 := ⟨fun _ => 4, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The program: one coherent query on its five wires, then a measurement of the response wire. -/
noncomputable def adversary : ProbOracleComp (QPorts (Fin 5) lend fun _ => Unit) Bool := do
  let _ ← ProbOracleComp.query (spec := QPorts (Fin 5) lend fun _ => Unit)
    (.inr ⟨true, Function.Embedding.refl _⟩)
  let x ← ProbOracleComp.query (spec := QPorts (Fin 5) lend fun _ => Unit)
    (.inl ⟨1, responseWire, .measure⟩)
  return x 0

/-- The program makes one coherent query. -/
theorem adversary_cost : OracleComp.IsCostBounded (portCost cost) adversary 1 :=
  (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 5) lend fun _ => Unit))
      (Sum.inr (Sum.inr ⟨true, Function.Embedding.refl _⟩))).bind fun _ =>
    (OracleComp.IsCostBounded.query (cost := portCost cost)
      (spec := probOracleSpec (QPorts (Fin 5) lend fun _ => Unit))
      (Sum.inr (Sum.inl ⟨1, responseWire, .measure⟩))).bind fun (x : Fin 1 → Bool) =>
        .pure (x 0) 0

/-- **The run theorem applied**: the runs from `sA` and `sB` have gates that differ in at most one
query. -/
theorem gatesDifferUntil (Ref : Type) [Fintype Ref] [DecidableEq Ref] :
    GatesDifferUntil Ref 2 1 (fun n => Prod.fst <$> (oracle.host (Fin 5)).runFrom adversary (sA n))
      (fun n => Prod.fst <$> (oracle.host (Fin 5)).runFrom adversary (sB n)) :=
  QMachine.gatesDifferUntil_runFrom Ref handlerCoupled adversary adversary_cost ⟨rfl, rfl⟩

/-- **Two worlds that draw the nonce uniformly**: from every state of the program's wires, the
probabilities of every event are within `1/2`. -/
theorem abs_sub_run_le {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card (Fin 5)) Ref Unit) (S : Set Bool) :
    |((({ oracle with init := sA <$> ProbComp.uniform (Fin 4 → Bool) } :
        QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit).run
        adversary ρ).toOuterMeasure S).toReal -
      ((({ oracle with init := sB <$> ProbComp.uniform (Fin 4 → Bool) } :
        QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty lend fun _ => Unit).run
        adversary ρ).toOuterMeasure S).toReal| ≤ 1 / 2 := by
  have h := QMachine.abs_sub_run_withInit_le handlerCoupled (by norm_num) adversary adversary_cost
    (PMF.pure ()) (fun _ => sA) (fun _ => sB) (fun _ => ⟨rfl, rfl⟩)
    (sA <$> ProbComp.uniform (Fin 4 → Bool))
    (sB <$> ProbComp.uniform (Fin 4 → Bool))
    (by rw [PMF.pure_bind, ProbComp.eval_map, ProbComp.eval_uniform])
    (by rw [PMF.pure_bind, ProbComp.eval_map, ProbComp.eval_uniform]) ρ S
  have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have hsqrt : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  simpa only [hcard, Nat.cast_ofNat, Nat.cast_one, hsqrt, one_mul,
    show (2 : ℝ) / 4 = 1 / 2 by norm_num] using h

end CslibFrontierTests.Crypto.UCQuantumQueryCoupling
