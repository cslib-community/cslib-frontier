/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Sampling a parameter for an oracle simulation

An oracle can remember a sampled parameter while giving the program a view independent of it.
`runWith_map_state_uniform_guess` gives the exact cost of guessing an index computed from
that view. If the simulation preserves a sampled parameter, `runWith_map_of_sampled_parameter`
transports a final check of the observed output against that parameter.
-/

public section

namespace Cslib.ProbOracleComp

open Probability
open scoped ENNReal

variable {Q State Visible α : Type} {spec : Q → Type}

/-- If every guess induces the same oracle on visible state, independently guessing the index
recorded by a postprocessor costs exactly the number of possible guesses. -/
theorem runWith_map_state_uniform_guess {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (reference : ι) (track : ι → (q : Q) → StateT State PMF (spec q))
    (view : State → Visible) (oracle : (q : Q) → StateT Visible PMF (spec q))
    (prog : ProbOracleComp spec α)
    (initial : State) (post : α × Visible → PMF (Bool × ι))
    (step : ∀ j q st, (track j q st).map (fun (a, t) => (a, view t)) =
      oracle q (view st)) :
    let μ (j : ι) := ((runWith (track j) prog initial).map
      (fun (a, st) => (a, view st))).bind post
    ((μ reference).map Prod.fst) true = (Fintype.card ι : ℝ≥0∞) * ((PMF.uniformOfFintype ι).bind
      (fun j => (μ j).map fun p => p.1 && decide (p.2 = j))) true := by
  intro μ
  have hμ (j : ι) : μ j = (runWith oracle prog (view initial)).bind post :=
    congrArg (·.bind post) (runWith_map_state _ oracle view (step j) prog initial)
  simp only [hμ]
  exact PMF.map_fst_apply_true_eq_card_mul_uniform_guess _

/-- Suppose a state simulation reconstructs the joint output and sampled parameter. If each
embedded run preserves that parameter and agrees with the corresponding comparison run on the
observed output, checking the output against the parameter gives the same law. -/
theorem runWith_map_of_sampled_parameter {Parameter Observation Output : Type}
    (prog : ProbOracleComp spec α) (embed : (q : Q) → StateT (State × Parameter) PMF (spec q))
    (initial : State) (read : α → Observation) (check : Parameter → Observation → Output)
    {prior : PMF Parameter} {tracked : PMF (α × State)} {relate : State → PMF (State × Parameter)}
    {observation : Parameter → PMF Observation}
    (hsim : (tracked.bind fun (out, st) => (relate st).map (out, ·)) =
      prior.bind fun t => runWith embed prog (initial, t))
    (hread : ∀ t, (runWith embed prog (initial, t)).map (fun p => read p.1) = observation t)
    (hparam : ∀ t q s, s.2 = t → ∀ a s', (a, s') ∈ (embed q s).support → s'.2 = t) :
    (prior.bind fun t => (observation t).map (check t)) =
      tracked.bind fun (out, st) => (relate st).map fun p => check p.2 (read out) := by
  let observe (p : α × State × Parameter) := check p.2.2 (read p.1)
  calc
    _ = (prior.bind fun t => runWith embed prog (initial, t)).map observe := by
      rw [PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun t _ => ?_
      have heq := congrArg (PMF.map (check t)) (hread t).symm
      simp only [PMF.map_comp, Function.comp_def] at heq
      refine heq.trans (PMF.map_congr_on_support _ _ _ fun (out, st, t') hm => ?_)
      have ht := runWith_invariant embed (fun s => s.2 = t) (hparam t) prog (initial, t)
        rfl out (st, t') hm
      exact congrArg (fun t => check t (read out)) ht.symm
    _ = _ := by
      rw [← hsim, PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, observe]

end Cslib.ProbOracleComp
