/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Languages.Probabilistic.QueryCount.ResultPotential
import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Amortized port costs for quantum machines

A caller pays for port calls. A handler may use credit in its private classical state to
pay part of the cost of its own calls. Neither wire renaming nor local device operations
consume this credit.

## Main results

* `OracleComp.IsCostBoundedWithPotential.simulate_wireMap` preserves the cost bound and the
  potential on returned values when relabeling wires.
* `QMachine.isCostBoundedWithPotential_host_runFrom` bounds the cost and remaining credit
  from a given initial state.
* `QMachine.isCostBounded_host_link_of_potential` bounds the cost after initialization.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open OracleComp (IsCostBoundedWithPotential)

/-- Relabeling the wires preserves both port costs and the potential on the result. -/
theorem _root_.Cslib.OracleComp.IsCostBoundedWithPotential.simulate_wireMap {ι V V' β : Type}
    {L Q : ι → Type} (f : V ↪ V') {cost : ι → ℕ} {Φ : β → ℕ}
    {program : ProbOracleComp (QPorts V L Q) β} {n : ℕ}
    (h : IsCostBoundedWithPotential (portCost (LE := L) (WZ := V) cost) Φ program n) :
    IsCostBoundedWithPotential (portCost (LE := L) (WZ := V') cost) Φ
      (ProbOracleComp.simulate (wireMap f) program) n := by
  induction h with
  | pure a n h => exact .pure a n h
  | liftBind q cont n _ ih =>
    rcases q with k | op | ⟨g, e⟩
    · exact .liftBind (spec := probOracleSpec (QPorts V' L Q))
        (cost := portCost cost) (Φ := Φ) (.inl k) _ n ih
    · exact .liftBind (spec := probOracleSpec (QPorts V' L Q))
        (cost := portCost cost) (Φ := Φ) (.inr (.inl (op.map f))) _ n ih
    · exact .liftBind (spec := probOracleSpec (QPorts V' L Q))
        (cost := portCost cost) (Φ := Φ) (.inr (.inr ⟨g, e.trans f⟩)) _ n ih

namespace QMachine

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- When every activation pays for imported calls and its next state, the caller's budget
plus the initial credit pays for all imported calls and the final state. -/
theorem isCostBoundedWithPotential_host_runFrom (M : QMachine O LI I LE E) (WC : Type) {c : ιE → ℕ}
    {cI : ιI → ℕ} (Φ : M.State → ℕ)
    (hq : ∀ q s, IsCostBoundedWithPotential (portCost (LE := LI) (WZ := O ⊕ LE q) cI)
      (fun x : E q × M.State => Φ x.2) ((M.handle q).run s) (c q + Φ s))
    {Z : ProbOracleComp (QPorts WC LE E) α} {n : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := LE) (WZ := WC) c) Z n) (s : M.State) :
    IsCostBoundedWithPotential (portCost (LE := LI) (WZ := WC ⊕ O) cI)
      (fun x : α × M.State => Φ x.2)
      ((M.host WC).runFrom Z s) (n + Φ s) := by
  refine Machine.isCostBoundedWithPotential_runFrom (M.host WC) (fun _ => le_rfl) Φ
    (fun q s => ?_) h s
  rcases q with op | ⟨q, e⟩
  · change IsCostBoundedWithPotential _ _ _ (0 + Φ s)
    rw [Nat.zero_add]
    exact .liftBind (spec := probOracleSpec (QPorts (WC ⊕ O) LI I))
      (cost := portCost (LE := LI) (WZ := WC ⊕ O) cI) (Φ := fun x => Φ x.2)
      (.inr (.inl (op.map Function.Embedding.inl))) (fun a => pure (a, s))
      (Φ s) fun a => .pure _ _ le_rfl
  · exact (hq q s).simulate_wireMap (resolve e)

/-- Assume `Φ₀` bounds the credit at every state, including unreachable ones. Linking the
caller to the machine increases its port budget by at most `Φ₀`, independently of the number
of activations. -/
theorem isCostBounded_host_link_of_potential (M : QMachine O LI I LE E) (WC : Type) {c : ιE → ℕ}
    {cI : ιI → ℕ} (Φ : M.State → ℕ) (Φ₀ : ℕ) (hΦ : ∀ s, Φ s ≤ Φ₀)
    (hq : ∀ q s, IsCostBoundedWithPotential (portCost (LE := LI) (WZ := O ⊕ LE q) cI)
      (fun x : E q × M.State => Φ x.2) ((M.handle q).run s) (c q + Φ s))
    {Z : ProbOracleComp (QPorts WC LE E) α} {Q : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := LE) (WZ := WC) c) Z Q) :
    OracleComp.IsCostBounded (portCost (LE := LI) (WZ := WC ⊕ O) cI) ((M.host WC).link Z)
      (Q + Φ₀) := by
  have hs : OracleComp.IsCostBounded (portCost (LE := LI) (WZ := WC ⊕ O) cI)
      (ProbOracleComp.sample (spec := QPorts (WC ⊕ O) LI I) M.init) 0 :=
    (ProbOracleComp.isCostBounded_sample (spec := QPorts (WC ⊕ O) LI I)
      (fun q => portCost (LE := LI) (WZ := WC ⊕ O) cI (.inr q)) M.init).of_le
        (by rintro (k | q) <;> exact le_rfl)
  exact hs.bind_zero_left (next := fun s => Prod.fst <$> (M.host WC).runFrom Z s) fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isCostBoundedWithPotential_host_runFrom M WC Φ hq h s).toIsCostBounded.mono
        (Nat.add_le_add_left (hΦ s) Q))

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
