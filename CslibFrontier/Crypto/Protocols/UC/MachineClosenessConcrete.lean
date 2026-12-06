/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.CloseTo
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo

/-!
# Statistical replacement of machines against query-bounded programs

`UC.MachineCloseness` bounds the distance between the runs of two closed machines by a budget on
the states of the first machine, for programs with any number of queries. This module gives the
complementary bound, which needs no invariant on the states: if every activation of `M₁` is
`ε`-close to the activation of `M₂` from the corresponding state, then a program that makes at most
`N` queries to the machine has `N * ε`-close runs, and `δ + N * ε`-close runs from `δ`-close
initial states. The states of the two machines are related by a map `rep`, so that the machines
may have different state types.

The typical use replaces an exact sampler inside a machine by an approximate one, for instance
exact uniform exponents by `PrimeOrderGroupFamily.sampleExp`: each activation that draws once is
`ε`-close, whatever the state.

## What is counted

The machine statements count the queries of the program to the machine, by
`ProbOracleComp.IsQueryBounded`: private samples of the program cost nothing. They are instances of
`OracleComp.closeTo_run_interpret_simulation` with the deterministic change of state
`fun s => PMF.pure (rep s)`, cost `0` for a private sample and cost `1` for a query.

The protocol statement is phrased with `Environment.PolyBounded`, which is a bound `pZ κ` on all
calls of the environment, its private samples included. The proof weakens that bound to a bound on
the queries alone before applying the machine statement. The error `δ κ + pZ κ * ε κ` is therefore
stated in the coarser count: an environment that draws many private samples and makes few queries
is charged for the samples too.

For static-corruption UC protocols the bound passes through `corruptRouter`, which makes at most
one activation of the protocol per query. Two protocols with close activations therefore emulate
each other with the dummy adversary as its own simulator.

All statements here are statistical: they have no computational assumption and hold for
environments and adversaries of unbounded computation.

## Main results

* `Cslib.Crypto.Protocols.UC.Machine.closeTo_closeEval_runFrom_of_isQueryBounded`: runs from
  corresponding states are `N * ε`-close, jointly with the final states.
* `Cslib.Crypto.Protocols.UC.Machine.closeTo_eval_run_of_isQueryBounded`: `Machine.run` is
  `δ + N * ε`-close.
* `Cslib.Crypto.Protocols.UC.Machine.indistinguishableWithin_run`: the same bound as
  `Game.IndistinguishableWithin` for Boolean programs with a query budget.
* `Cslib.Crypto.Protocols.UC.closeTo_closeEval_corruptRouter_handle`: static-corruption routing
  preserves closeness of activations.
* `Cslib.Crypto.Protocols.UC.emulatesDummyWithin_of_closeTo_handle`: protocols with close
  activations emulate each other in the sense of `EmulatesDummyWithin`.

## References

These bounds are original infrastructure. The accumulation of error over a cost-bounded program is
`Cslib.OracleComp.closeTo_run_interpret_simulation`, and the laws of fixed-state and initialized
machine runs are `Machine.closeEval_runFrom_eq_interpret` and `Machine.eval_run_eq_bind_closeEval`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal NNReal

namespace Machine

variable {ιE : Type} {E : ιE → Type} {α : Type}

/-- **Statistical replacement against a query-bounded program.** Let `rep` map the states of `M₁`
to states of `M₂`, and suppose every activation of `M₁`, with its final state mapped by `rep`, is
`ε`-close to the activation of `M₂` from the mapped state. Then a program making at most `N`
queries to the machine, run from corresponding states, gives `N * ε`-close joint distributions of
result and final state. Private samples of the program are not counted. -/
theorem closeTo_closeEval_runFrom_of_isQueryBounded (M₁ M₂ : Machine OracleSpec.empty E)
    (rep : M₁.State → M₂.State) {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo ((closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep))
      (closeEval ((M₂.handle q).run (rep s))) ε)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N) (s : M₁.State) :
    CloseTo ((closeEval (M₁.runFrom prog s)).map (Prod.map _root_.id rep))
      (closeEval (M₂.runFrom prog (rep s))) (N * ε) := by
  have h := OracleComp.closeTo_run_interpret_simulation (Sum.elim (fun _ => 0) fun _ => 1)
    (fun q t => (closeProgram (M₁.handler q t)).eval)
    (fun q t => (closeProgram (M₂.handler q t)).eval)
    (fun t => PMF.pure (rep t)) ε (fun q t => ?_) prog hN s
  · rw [closeEval_runFrom_eq_interpret, closeEval_runFrom_eq_interpret]
    simp only [PMF.pure_bind, PMF.pure_map] at h
    exact h
  · rcases q with k | q
    · change CloseTo
        ((closeEval ((M₁.handler (.inl k)).run t)).bind fun x => (PMF.pure (rep x.2)).map (x.1, ·))
        ((PMF.pure (rep t)).bind fun t' => closeEval ((M₂.handler (.inl k)).run t')) _
      rw [PMF.pure_bind, closeEval_handler_coin, closeEval_handler_coin]
      simp only [PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · change CloseTo
        ((closeEval ((M₁.handle q).run t)).bind fun x => (PMF.pure (rep x.2)).map (x.1, ·))
        ((PMF.pure (rep t)).bind fun t' => closeEval ((M₂.handle q).run t')) (((1 : ℕ) : ℝ≥0∞) * ε)
      rw [PMF.pure_bind, Nat.cast_one, one_mul]
      simp only [PMF.pure_map]
      exact hstep q t

/-- **Statistical replacement for `Machine.run`.** If moreover the initial states, mapped by
`rep`, are `δ`-close, then a program making at most `N` queries to the machine has
`δ + N * ε`-close runs. -/
theorem closeTo_eval_run_of_isQueryBounded (M₁ M₂ : Machine OracleSpec.empty E)
    (rep : M₁.State → M₂.State) {δ ε : ℝ≥0∞}
    (hinit : CloseTo (M₁.init.eval.map rep) M₂.init.eval δ)
    (hstep : ∀ q s, CloseTo ((closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep))
      (closeEval ((M₂.handle q).run (rep s))) ε)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N) :
    CloseTo (M₁.run prog).eval (M₂.run prog).eval (δ + N * ε) := by
  rw [eval_run_eq_bind_closeEval, eval_run_eq_bind_closeEval, add_comm]
  have h₁ := CloseTo.bind_right M₁.init.eval
    (f := fun s => (closeEval (M₁.runFrom prog s)).map Prod.fst)
    (g := fun s => (closeEval (M₂.runFrom prog (rep s))).map Prod.fst) fun s _ => by
      have h := (closeTo_closeEval_runFrom_of_isQueryBounded M₁ M₂ rep hstep hN s).map Prod.fst
      rwa [PMF.map_comp] at h
  have h₂ := hinit.bind_left fun s => (closeEval (M₂.runFrom prog s)).map Prod.fst
  rw [PMF.bind_map] at h₂
  exact h₁.trans h₂

/-- **Concrete indistinguishability of two machine families.** For Boolean programs, the bound of
`closeTo_eval_run_of_isQueryBounded` is `Game.IndistinguishableWithin` at the resource "at most
`N` queries to the machine", with error `δ κ + N * ε κ`. The resource counts queries only; a
bound on all calls of a program, as in `Environment.PolyBounded`, implies it. This is the form
that `emulatesDummyWithin_of_closeTo_handle` applies to the routed protocol machines. -/
theorem indistinguishableWithin_run (M₁ M₂ : ℕ → Machine OracleSpec.empty E)
    (rep : ∀ κ, (M₁ κ).State → (M₂ κ).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ, CloseTo ((M₁ κ).init.eval.map (rep κ)) (M₂ κ).init.eval (δ κ))
    (hstep : ∀ κ q s, CloseTo
      ((closeEval (((M₁ κ).handle q).run s)).map (Prod.map _root_.id (rep κ)))
      (closeEval (((M₂ κ).handle q).run (rep κ s))) (ε κ)) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → ProbOracleComp E Bool) κ => ((M₁ κ).run (D κ)).eval)
      (fun D κ => ((M₂ κ).run (D κ)).eval)
      (fun κ N D => (D κ).IsQueryBounded N) (fun κ N => δ κ + N * ε κ) := fun κ N D hD => by
  have h := closeTo_eval_run_of_isQueryBounded (M₁ κ) (M₂ κ) (rep κ) (hinit κ) (hstep κ) hD
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

end Machine

/-! ### Static-corruption protocols -/

section Protocols

variable {n : ℕ} {In Out NetQ NetR : Type}

/-- Static-corruption routing preserves closeness of activations: a routed query makes one
activation of the protocol or none. -/
theorem closeTo_closeEval_corruptRouter_handle (C : Finset (Fin n))
    (P₁ P₂ : Machine OracleSpec.empty (protocolSpec n In Out NetQ NetR))
    (rep : P₁.State → P₂.State) {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo ((Machine.closeEval ((P₁.handle q).run s)).map (Prod.map id rep))
      (Machine.closeEval ((P₂.handle q).run (rep s))) ε)
    (q : (Fin n × In) ⊕ RoutedNetQ n In NetQ) (s : P₁.State) :
    CloseTo
      ((Machine.closeEval (((corruptRouter C P₁).handle q).run s)).map (Prod.map id rep))
      (Machine.closeEval (((corruptRouter C P₂).handle q).run (rep s))) ε := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | q⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi]
      erw [StateT.run_pure, StateT.run_pure, Machine.closeEval_pure, Machine.closeEval_pure,
        PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact hstep _ s
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C P₁ hi, closeEval_corruptRouter_inr_inl_mem C P₂ hi,
        PMF.map_comp]
      have h := (hstep (.inl (i, x)) s).map fun p => (Sum.inl (β := NetR) p.1, p.2)
      rwa [PMF.map_comp] at h
    · erw [closeEval_corruptRouter_inr_inl_notMem C P₁ hi,
        closeEval_corruptRouter_inr_inl_notMem C P₂ hi, PMF.pure_map]
      exact (CloseTo.refl _).mono zero_le
  · erw [closeEval_corruptRouter_inr_inr, closeEval_corruptRouter_inr_inr, PMF.map_comp]
    have h := (hstep (.inr q) s).map fun p => (Sum.inr (α := Option Out) p.1, p.2)
    rwa [PMF.map_comp] at h

/-- **Statistical emulation from close activations.** Let two protocols with the same interface
have, at every security parameter and corrupted set, `δ κ`-close initial states and `ε κ`-close
activations, along state maps `rep κ C`. Then the first emulates the second with the dummy
adversary as its own simulator: an environment with call bound `pZ κ` distinguishes them with
advantage at most `δ κ + pZ κ * ε κ`. No computational assumption is used.

`Environment.PolyBounded` bounds all calls of the environment, its private samples included, by
`pZ κ`. Only its queries reach the protocol, so the proof weakens the bound to
`ProbOracleComp.IsQueryBounded` and applies `Machine.indistinguishableWithin_run`, which counts
queries directly. -/
theorem emulatesDummyWithin_of_closeTo_handle {π₁ π₂ : Protocol n In Out NetQ NetR}
    (rep : ∀ κ C, (π₁ κ C).State → (π₂ κ C).State) {δ ε : ℕ → ℝ≥0}
    (hinit : ∀ κ C, CloseTo ((π₁ κ C).init.eval.map (rep κ C)) (π₂ κ C).init.eval (δ κ))
    (hstep : ∀ κ C q s, CloseTo
      ((Machine.closeEval (((π₁ κ C).handle q).run s)).map (Prod.map id (rep κ C)))
      (Machine.closeEval (((π₂ κ C).handle q).run (rep κ C s))) (ε κ)) :
    EmulatesDummyWithin π₁ π₂ 1 (fun pZ κ => δ κ + pZ.eval κ * ε κ) := by
  refine ⟨dummyAdversary n _ _, dummyAdversary_polyBounded n _ _, fun C Z pZ hZ κ z => ?_⟩
  have hN : ProbOracleComp.IsQueryBounded (Z κ z) (pZ.eval κ) :=
    (hZ κ z).of_le fun q => by cases q <;> simp
  rw [advantage, exec_dummyAdversary, exec_dummyAdversary]
  exact Machine.indistinguishableWithin_run (fun κ => corruptRouter C (π₁ κ C))
    (fun κ => corruptRouter C (π₂ κ C)) (fun κ => rep κ C) (fun κ => hinit κ C)
    (fun κ => closeTo_closeEval_corruptRouter_handle C _ _ (rep κ C) (hstep κ C))
    κ (pZ.eval κ) (fun κ => Z κ z) hN

end Protocols

end Cslib.Crypto.Protocols.UC
