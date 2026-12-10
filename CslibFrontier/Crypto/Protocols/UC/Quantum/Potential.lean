/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Languages.Probabilistic.QueryCount.Potential
import CslibFrontier.Crypto.Protocols.UC.Machine.Potential
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Port costs paid for by a potential

A quantum machine whose activations make port calls of their own passes a program's port budget
on to its imports. When an activation answering `q` from `s` and ending in `s'` costs at most
`c q + Φ s - Φ s'` on the imports' port costs, for a potential `Φ ≤ Φ₀` on the machine's state, a
program whose port calls cost at most `Q` is linked against the hosted machine into a program
whose calls of the imports cost at most `Q + Φ₀` (`QMachine.isCostBounded_host_link_of_pot`).
This is the program that `QMachine.run_comp` hands to the inner machine. Device operations and
private samples cost nothing (`portCost`).

## Main results

* `Cslib.OracleComp.IsCostBoundedPot.simulate_wireMap`: renaming the wires keeps port costs.
* `QMachine.isCostBoundedPot_host_runFrom`: a program run against a hosted machine whose
  activations are paid for by a potential.
* `QMachine.isCostBounded_host_link_of_pot`: **the cost of the program handed to the imports**.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum
open OracleComp (IsCostBoundedPot)

/-- **Wires renamed**: a program with its device operations and lent wires renamed by `wireMap`
has the same port costs. -/
theorem _root_.Cslib.OracleComp.IsCostBoundedPot.simulate_wireMap {ι V V' β : Type}
    {L Q : ι → Type} (f : V ↪ V') {cost : ι → ℕ} {Φ : β → ℕ}
    {program : ProbOracleComp (QPorts V L Q) β} {n : ℕ}
    (h : IsCostBoundedPot (portCost (LE := L) (WZ := V) cost) Φ program n) :
    IsCostBoundedPot (portCost (LE := L) (WZ := V') cost) Φ
      (ProbOracleComp.simulate (wireMap f) program) n := by
  induction h with
  | pure a n h => exact .pure a n h
  | liftBind q cont n _ ih =>
    rw [ProbOracleComp.simulate_bind]
    rcases q with k | op | ⟨g, e⟩
    · have hq : ProbOracleComp.simulate (wireMap (L := L) (Q := Q) f)
          (OracleComp.query (spec := probOracleSpec (QPorts V L Q)) (Sum.inl k)) =
          OracleComp.query (spec := probOracleSpec (QPorts V' L Q)) (Sum.inl k) :=
        OracleComp.substitute_query _ _
      rw [hq]
      exact .liftBind (Sum.inl k) _ n ih
    · have hq : ProbOracleComp.simulate (wireMap (L := L) (Q := Q) f)
          (OracleComp.query (spec := probOracleSpec (QPorts V L Q)) (Sum.inr (Sum.inl op))) =
          OracleComp.query (spec := probOracleSpec (QPorts V' L Q))
            (Sum.inr (Sum.inl (op.map f))) :=
        OracleComp.substitute_query _ _
      rw [hq]
      exact .liftBind (Sum.inr (Sum.inl (op.map f))) _ n ih
    · have hq : ProbOracleComp.simulate (wireMap (L := L) (Q := Q) f)
          (OracleComp.query (spec := probOracleSpec (QPorts V L Q))
            (Sum.inr (Sum.inr (⟨g, e⟩ : Σ g, L g ↪ V)))) =
          OracleComp.query (spec := probOracleSpec (QPorts V' L Q))
            (Sum.inr (Sum.inr (⟨g, e.trans f⟩ : Σ g, L g ↪ V'))) :=
        OracleComp.substitute_query _ _
      rw [hq]
      exact .liftBind (Sum.inr (Sum.inr (⟨g, e.trans f⟩ : Σ g, L g ↪ V'))) _ n ih

namespace QMachine

variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- **A program run against a hosted quantum machine whose activations are paid for by a
potential**: if the activation answering `q` from `s` costs at most `c q + Φ s - Φ s'` on the
imports' port costs `cI`, a program whose port calls cost at most `n` (port costs `c`) costs at
most `n + Φ s - Φ s_final`. Device operations and private samples cost nothing. -/
theorem isCostBoundedPot_host_runFrom (M : QMachine O LI I LE E) (WC : Type) {c : ιE → ℕ}
    {cI : ιI → ℕ} (Φ : M.State → ℕ)
    (hq : ∀ q s, IsCostBoundedPot (portCost (LE := LI) (WZ := O ⊕ LE q) cI)
      (fun x : E q × M.State => Φ x.2) ((M.handle q).run s) (c q + Φ s))
    {Z : ProbOracleComp (QPorts WC LE E) α} {n : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := LE) (WZ := WC) c) Z n) (s : M.State) :
    IsCostBoundedPot (portCost (LE := LI) (WZ := WC ⊕ O) cI) (fun x : α × M.State => Φ x.2)
      ((M.host WC).runFrom Z s) (n + Φ s) := by
  refine Machine.isCostBoundedPot_runFrom (M.host WC) (fun _ => rfl) Φ (fun q s => ?_) h s
  rcases q with op | ⟨q, e⟩
  · change IsCostBoundedPot _ _
      (OracleComp.query (spec := probOracleSpec (QPorts (WC ⊕ O) LI I))
        (.inr (.inl (op.map Function.Embedding.inl))) >>= fun a => pure (a, s)) _
    exact (IsCostBoundedPot.liftBind (spec := probOracleSpec (QPorts (WC ⊕ O) LI I))
      (cost := portCost (LE := LI) (WZ := WC ⊕ O) cI)
      (Φ := fun x : probOracleSpec (QPorts (WC ⊕ O) LI I)
        (.inr (.inl (op.map Function.Embedding.inl))) × M.State => Φ x.2)
      (.inr (.inl (op.map Function.Embedding.inl))) (fun a => pure (a, s)) (Φ s)
      fun a => .pure (a, s) (Φ s) le_rfl).mono (by change Φ s + 0 ≤ 0 + Φ s; omega)
  · exact (hq q s).simulate_wireMap (resolve e)

/-- **The cost of the program handed to the imports**: if `Φ ≤ Φ₀` and every activation of `M`
answering `q` from `s` costs at most `c q + Φ s - Φ s'` on the imports (port costs `cI`), then a
program whose port calls cost at most `Q` (port costs `c`) is linked against the hosted `M` into a
program whose calls of the imports cost at most `Q + Φ₀`. This is the program that
`QMachine.run_comp` hands to the inner machine. -/
theorem isCostBounded_host_link_of_pot (M : QMachine O LI I LE E) (WC : Type) {c : ιE → ℕ}
    {cI : ιI → ℕ} (Φ : M.State → ℕ) (Φ₀ : ℕ) (hΦ : ∀ s, Φ s ≤ Φ₀)
    (hq : ∀ q s, IsCostBoundedPot (portCost (LE := LI) (WZ := O ⊕ LE q) cI)
      (fun x : E q × M.State => Φ x.2) ((M.handle q).run s) (c q + Φ s))
    {Z : ProbOracleComp (QPorts WC LE E) α} {Q : ℕ}
    (h : OracleComp.IsCostBounded (portCost (LE := LE) (WZ := WC) c) Z Q) :
    OracleComp.IsCostBounded (portCost (LE := LI) (WZ := WC ⊕ O) cI) ((M.host WC).link Z)
      (Q + Φ₀) := by
  have hs : OracleComp.IsCostBounded (portCost (LE := LI) (WZ := WC ⊕ O) cI)
      (ProbOracleComp.sample (spec := QPorts (WC ⊕ O) LI I) M.init) 0 :=
    (ProbOracleComp.isCostBounded_sample (spec := QPorts (WC ⊕ O) LI I)
      (fun q => portCost (LE := LI) (WZ := WC ⊕ O) cI (.inr q)) M.init).of_le fun q => by
        rcases q with k | q
        · exact le_rfl
        · exact le_rfl
  have := hs.bind (next := fun s => Prod.fst <$> (M.host WC).runFrom Z s) (m := Q + Φ₀) fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isCostBoundedPot_host_runFrom M WC Φ hq h s).toIsCostBounded.mono
        (by have := hΦ s; omega))
  rw [Nat.zero_add] at this
  exact this

end QMachine

end Cslib.Crypto.Protocols.UC.Quantum
