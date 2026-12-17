/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

/-!
# One shared counter and an ordered loan

The environment lends two of its three wires. It can call the setup directly,
through the adversary or through a party. All three paths must reach the same
counter. On a gate request we also check the actual operation on the joint register.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum.SharedTest

open Cslib.Quantum
open scoped Cslib.OracleSpec

abbrev LG (_ : ℕ) (_ : Bool) := Fin 2
abbrev LP (_ : ℕ) (_ : Fin 1 × Unit) := Fin 2
abbrev LN (_ : ℕ) (_ : Unit) := Empty
abbrev LA (_ : ℕ) (_ : Bool) := Fin 2
abbrev Reply (_ : Bool) := ℕ
abbrev Device (V : Type) := QPorts V (fun _ : Empty => Empty) OracleSpec.empty

abbrev counter (op : QOp (Fin 2)) : QGlobalSetup LG Reply := fun _ => {
  State := ℕ
  init := pure 0
  handle b s := do
    if b then
      let _ ← ProbOracleComp.query (spec := Device (Empty ⊕ Fin 2))
        (.inl (op.map Function.Embedding.inr))
    pure (s, s + 1) }

abbrev party : QGlobalProtocol 1 Unit ℕ Unit Unit LG Reply (fun _ => Empty) LP LN :=
  fun _ _ => {
    State := ℕ
    init := pure 0
    handle
      | .inl _ => fun s => do
        let v ← ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin 2) (LG 0) Reply)
          (.inr ⟨false, Function.Embedding.inr⟩)
        pure (some v, s + 1)
      | .inr _ => fun s => pure ((), s) }

abbrev adv : QGlobalExecAdversary 1 Unit ℕ Unit Unit Bool ℕ LG Reply LP LN LA where
  Reg _ := Empty
  machine k _ := {
    State := ℕ
    init := pure 0
    handle b s := do
      let v ← ProbOracleComp.query (spec := QPorts (Empty ⊕ Fin 2)
        (Sum.elim (Sum.elim (LP k) (LN k)) (LG k))
        (netSpec (RoutedNetQ 1 Unit Unit) (RoutedNetR ℕ Unit) ⊕ₒ Reply))
        (.inr ⟨.inr b, Function.Embedding.inr⟩)
      pure (v, s + 1) }

abbrev Port := QPorts (Fin 3) (Sum.elim (Sum.elim (LP 0) (LA 0)) (LG 0))
  (execSpec 1 Unit ℕ Bool ℕ ⊕ₒ Reply)
abbrev Advice := DeviceState (Wires.card (Fin 3)) Unit Unit

variable (e : Fin 2 ↪ Fin 3) (op : QOp (Fin 2))

def probe : ProbOracleComp Port Bool := do
  let a ← ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)
  let b ← ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inr false), e⟩)
  let c ← ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inl (0, ())), e⟩)
  let d ← ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)
  return decide (a = 0 ∧ b = 1 ∧ c = some 2 ∧ d = 3)

def tester (ρ : Advice) : QGlobalEnvironment 1 Unit ℕ Bool ℕ LG Reply LP LA where
  Reg _ := Fin 3
  init _ _ := ρ
  prog _ _ := probe e

abbrev system := qgExecMachine (counter op) party adv 0 ∅

private theorem direct_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inr false, e⟩)) ((a, p), s) =
      pure (s, ((a, p), s + 1)) := rfl

private theorem adv_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inr false), e⟩)) ((a, p), s) =
      pure (s, ((a + 1, p), s + 1)) := rfl

private theorem party_run (a p s : ℕ) :
    ((system op).host (Fin 3)).runFrom
        (ProbOracleComp.query (spec := Port) (.inr ⟨.inl (.inl (0, ())), e⟩)) ((a, p), s) =
      pure (some s, ((a, p + 1), s + 1)) := rfl

/-- Only the adversary and the party advance their own counters. All four calls
advance the shared counter. -/
theorem schedule (a p : ℕ) :
    ((system op).host (Fin 3)).runFrom (probe e) ((a, p), 0) =
      pure (true, ((a + 1, p + 1), 4)) := by
  unfold probe
  erw [Machine.runFrom_bind, direct_run, pure_bind, Machine.runFrom_bind, adv_run, pure_bind,
    Machine.runFrom_bind, party_run, pure_bind, Machine.runFrom_bind, direct_run, pure_bind]
  rfl

-- The shared counter has the same trace for every initial environment state.
example (ρ : Advice) :
    qgExec (counter op) party adv ∅ (tester e ρ) 0 [] = PMF.pure true := by
  unfold qgExec
  change (system op).run (probe e) ρ = _
  erw [QMachine.run_of_init_pure (system op) _ _ (((0 : ℕ), (0 : ℕ)), 0) (by rfl)]
  erw [schedule]
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure]
  simp

-- The disabled party port cannot advance the setup counter, even with a nonempty loan.
example (a p s : ℕ) :
    let M := qgExecMachine (counter op) party adv 0 {0}
    (((M.host (Fin 3)).handle (.inr ⟨.inl (.inl (0, ())), e⟩)).run ((a, p), s)) =
      pure (none, ((a, p), s)) := by
  exact qgExecMachine_host_party_of_mem (counter op) party adv 0 {0} (i := 0) (by simp)
    () e ((a, p), s)

-- A reordered pair must reach the device in the same order, even for a nonsymmetric gate.
example (a p s : ℕ) :
    ((((system op).host (Fin 3)).handle (.inr ⟨.inr true, e⟩)).run ((a, p), s)) =
      (do
        let _ ← ProbOracleComp.query (spec := Device (Fin 3 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
          (.inl (op.map (e.trans Function.Embedding.inl)))
        pure (s, ((a, p), s + 1))) := by
  rfl

-- Relaying the same operation through the adversary also advances its local counter.
example (a p s : ℕ) :
    ((((system op).host (Fin 3)).handle (.inr ⟨.inl (.inr true), e⟩)).run ((a, p), s)) =
      (do
        let _ ← ProbOracleComp.query (spec := Device (Fin 3 ⊕ ((Empty ⊕ Empty) ⊕ Empty)))
          (.inl (op.map (e.trans Function.Embedding.inl)))
        pure (s, ((a + 1, p), s + 1))) := by
  rfl

end Cslib.Crypto.Protocols.UC.Quantum.SharedTest
