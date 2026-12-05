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
public import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Statistical replacement of machines against query-bounded programs

`UC.MachineCloseness` bounds the distance between the runs of two closed machines by a budget on
the states of the first machine, for programs with any number of queries. This module gives the
complementary bound, which needs no invariant on the states: if every activation of `M₁` is
`ε`-close to the activation of `M₂` from the corresponding state, then a program that makes at most
`N` queries to the machine has `N * ε`-close runs, and `δ + N * ε`-close runs from `δ`-close
initial states. Private samples of the program are free. The states of the two machines are
related by a map `rep`, so that the machines may have different state types.

The typical use replaces an exact sampler inside a machine by an approximate one, for instance
exact uniform exponents by `PrimeOrderGroupFamily.sampleExp`: each activation that draws once is
`ε`-close, whatever the state.

For static-corruption UC protocols the bound passes through `corruptRouter`, which makes at most
one activation of the protocol per query. Two protocols with close activations therefore emulate
each other with the dummy adversary as its own simulator, with error `δ κ + pZ κ * ε κ` against
environments making `pZ κ` calls.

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

These bounds are original infrastructure. The underlying accumulation of error over a
query-bounded program is `Cslib.OracleComp.IsCostBounded.closeTo_runWith`.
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
result and final state. -/
theorem closeTo_closeEval_runFrom_of_isQueryBounded (M₁ M₂ : Machine OracleSpec.empty E)
    (rep : M₁.State → M₂.State) {ε : ℝ≥0∞}
    (hstep : ∀ q s, CloseTo ((closeEval ((M₁.handle q).run s)).map (Prod.map _root_.id rep))
      (closeEval ((M₂.handle q).run (rep s))) ε)
    {prog : ProbOracleComp E α} {N : ℕ} (hN : prog.IsQueryBounded N) (s : M₁.State) :
    CloseTo ((closeEval (M₁.runFrom prog s)).map (Prod.map _root_.id rep))
      (closeEval (M₂.runFrom prog (rep s))) (N * ε) := by
  induction prog using OracleComp.induction generalizing s N with
  | pure a =>
    simp only [runFrom_pure, closeEval_pure, PMF.pure_map, Prod.map_apply, _root_.id_eq]
    exact (CloseTo.refl _).mono zero_le
  | query_bind q cont ih =>
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hN
    simp only [PFunctor.FreeM.bind_eq_bind]
    rw [runFrom_bind M₁, runFrom_bind M₂, closeEval_bind, closeEval_bind, PMF.map_bind]
    rcases q with k | q
    · rw [runFrom_query_inl M₁, runFrom_query_inl M₂, closeEval_map, closeEval_map,
        PMF.bind_map, PMF.bind_map]
      exact CloseTo.bind_right _ fun a _ => ih a (hcont a) s
    · erw [runFrom_query, runFrom_query]
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel hle).symm⟩
      have h₁ := CloseTo.bind_right (closeEval ((M₁.handle q).run s))
        (f := fun x => (closeEval (M₁.runFrom (cont x.1) x.2)).map (Prod.map _root_.id rep))
        (g := fun x => closeEval (M₂.runFrom (cont x.1) (rep x.2)))
        fun x _ => ih x.1 (hcont x.1) x.2
      have h₂ := (hstep q s).bind_left fun y => closeEval (M₂.runFrom (cont y.1) y.2)
      rw [PMF.bind_map] at h₂
      refine (h₁.trans h₂).mono (le_of_eq ?_)
      rw [Nat.cast_succ, add_mul, one_mul]
      rfl

/-- The law of `M.run prog`: sample the initial state, run `prog`, and keep its result. -/
private theorem eval_run_eq (M : Machine OracleSpec.empty E) (prog : ProbOracleComp E α) :
    (M.run prog).eval = M.init.eval.bind fun s => (closeEval (M.runFrom prog s)).map Prod.fst := by
  simp only [run, link, closeProgram_bind, closeProgram_sample, ProbComp.eval_bind,
    closeProgram_map, ProbComp.eval_map, closeEval]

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
  rw [eval_run_eq, eval_run_eq, add_comm]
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
`N` queries to the machine", with error `δ κ + N * ε κ`. -/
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
adversary as its own simulator: an environment making at most `pZ κ` calls distinguishes them with
advantage at most `δ κ + pZ κ * ε κ`. No computational assumption is used. -/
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
  have h := Machine.closeTo_eval_run_of_isQueryBounded (corruptRouter C (π₁ κ C))
    (corruptRouter C (π₂ κ C)) (rep κ C) (hinit κ C)
    (closeTo_closeEval_corruptRouter_handle C _ _ (rep κ C) (hstep κ C)) hN
  rw [advantage, exec_dummyAdversary, exec_dummyAdversary]
  exact Game.closeTo_iff_advantage_le.mp (by
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using h)

end Protocols

end Cslib.Crypto.Protocols.UC
